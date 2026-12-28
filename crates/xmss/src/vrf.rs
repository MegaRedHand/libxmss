//! leanVRF: one secret for each slot, under one root.
//!
//! A tree of height 32 over SHAKE256 holds one leaf for each of `2^32` slots, which commits to the slot's
//! secret. The secret is the output of the VRF, and with the 32 siblings above its leaf it is its own proof.
//!
//! A key covers all slots, or, on a test network, a range of them: each part of the tree without a slot of the
//! range is then one hash. Such a key has another root.
//!
//! One seed makes one key. Whoever has the seed knows every secret.

use crate::dispatch::Engine;
use crate::hash::Seed;
use crate::parallel;
use crate::sponge::Sponge;
use crate::vrf_lanes::{BATCH_LOG, value_at};
pub use crate::vrf_lanes::{Claim, PROOF_LEN, VALUE_LEN, Value};
use crate::wipe::WipeStack;

/// The height of the tree.
pub const HEIGHT: u32 = 32;

/// The secret of a slot, then the siblings of the nodes above its leaf.
pub type Proof = [u8; PROOF_LEN];

/// Whether `proof` shows that its first 40 bytes are the secret of `slot` under `root`.
pub fn verify(root: &[u8], slot: u64, proof: &[u8]) -> bool {
    match Claim::new(root, slot, proof) {
        None => false,
        Some(claim) => Engine::detect().vrf_verify(&[claim])[0],
    }
}

/// Whether each claim holds, several at a time.
pub fn verify_batch(claims: &[Claim]) -> Vec<bool> {
    let engine = Engine::detect();
    let width = engine.width();
    let mut out = Vec::new();
    let mut i = 0;
    while i < claims.len() {
        let end = if claims.len() - i < width {
            claims.len()
        } else {
            i + width
        };
        let valid = engine.vrf_verify(&claims[i..end]);
        let mut k = 0;
        while k < end - i {
            out.push(valid[k]);
            k += 1;
        }
        i = end;
    }
    out
}

/// The seed and the slots of a tree, both ends included.
pub(crate) struct Tree {
    pub(crate) seed: Seed,
    pub(crate) first: u32,
    pub(crate) last: u32,
}

/// Consecutive nodes of one height, from index `start` on.
struct Run {
    start: u64,
    nodes: Vec<Value>,
}

impl Run {
    /// Node `index`, which the run has.
    fn node(&self, index: u64) -> Value {
        self.nodes[(index - self.start) as usize]
    }
}

impl Tree {
    /// Whether node `index` of height `z` is above no slot of the range.
    fn outside(&self, z: u32, index: u64) -> bool {
        index > self.last as u64 >> z || index < self.first as u64 >> z
    }

    /// Whether node `index` of height `z` is above slots of the range only.
    fn inside(&self, z: u32, index: u64) -> bool {
        index << z >= self.first as u64 && ((index + 1) << z) - 1 <= self.last as u64
    }

    /// What stands for a node that is above no slot of the range.
    fn surrogate(&self, z: u32, index: u64) -> Value {
        Sponge::new()
            .absorb(b"VRF_SURROGATE")
            .absorb(&self.seed)
            .absorb(&index.to_le_bytes())
            .absorb(&[z as u8])
            .shake256()
    }

    /// `run`, of height `z`, with the surrogates in their places.
    fn prune(&self, z: u32, mut run: Run) -> Run {
        let mut i = 0;
        while i < run.nodes.len() {
            let index = run.start + i as u64;
            if self.outside(z, index) {
                run.nodes[i] = self.surrogate(z, index);
            }
            i += 1;
        }
        run
    }

    /// The nodes of height `z + 1` above `run`, whole pairs of height `z`.
    fn above(&self, engine: Engine, z: u32, run: &Run) -> Run {
        let above = Run {
            start: run.start / 2,
            nodes: engine.vrf_pairs(&run.nodes),
        };
        self.prune(z + 1, above)
    }

    /// The heights 0 to `top <= 10` below node `index` of height `top`, and the secret of the leaf numbered
    /// `wanted` among them.
    #[inline(never)]
    fn leaves(&self, engine: Engine, top: u32, index: u64, wanted: usize) -> (Value, Vec<Run>) {
        let start = index << top;
        let batch = start >> BATCH_LOG;
        let skip = (start - (batch << BATCH_LOG)) as usize;
        let (secret, nodes) = engine.vrf_leaves(&self.seed, batch, skip, 1 << top, wanted);
        let leaves = self.prune(0, Run { start, nodes });
        (secret, self.climb(engine, leaves, 0, top))
    }

    /// `run`, whole nodes of height `z`, and the heights above it up to `top`.
    fn climb(&self, engine: Engine, run: Run, z: u32, top: u32) -> Vec<Run> {
        let mut levels = vec![run];
        let mut i = z;
        while i < top {
            let above = self.above(engine, i, &levels[(i - z) as usize]);
            levels.push(above);
            i += 1;
        }
        levels
    }

    /// Node `batch` of the height of a batch of secrets.
    fn batch_root(&self, engine: Engine, batch: u64) -> Value {
        if self.outside(BATCH_LOG, batch) {
            return self.surrogate(BATCH_LOG, batch);
        }
        let (_, levels) = self.leaves(engine, BATCH_LOG, batch, 0);
        levels[BATCH_LOG as usize].node(batch)
    }

    /// The heights 10 to `top` below the nodes `from..to` of height `top`.
    fn batches(&self, engine: Engine, top: u32, from: u64, to: u64) -> Vec<Run> {
        let start = from << (top - BATCH_LOG);
        let end = to << (top - BATCH_LOG);
        let mut nodes = Vec::new();
        let mut batch = start;
        while batch < end {
            if self.inside(BATCH_LOG, batch) {
                let roots = engine.vrf_roots(&self.seed, batch);
                let mut k = 0;
                while k < engine.width() && batch < end && self.inside(BATCH_LOG, batch) {
                    nodes.push(roots[k]);
                    batch += 1;
                    k += 1;
                }
            } else {
                nodes.push(self.batch_root(engine, batch));
                batch += 1;
            }
        }
        self.climb(engine, Run { start, nodes }, BATCH_LOG, top)
    }

    /// The nodes `from..to` of height `z`. All take memory at once: see [`Tree::step`].
    #[inline(never)]
    pub(crate) fn nodes(&self, engine: Engine, z: u32, from: u64, to: u64) -> Vec<Value> {
        let mut out = Vec::new();
        if z < BATCH_LOG {
            let mut index = from;
            while index < to {
                let (_, levels) = self.leaves(engine, z, index, 0);
                out.push(levels[z as usize].node(index));
                index += 1;
            }
        } else {
            let levels = self.batches(engine, z, from, to);
            append(&mut out, &levels[(z - BATCH_LOG) as usize].nodes);
        }
        out
    }

    /// How many nodes of height `z <= 16` to make at once: those above 65,536 slots, which fill the lanes of
    /// every engine.
    pub(crate) fn step(z: u32) -> u64 {
        1 << (16 - z)
    }

    /// The height of the nodes that a key keeps, about as many as the slots below each: half of that of a tree
    /// over as many slots as the range has.
    fn kept(&self) -> u32 {
        let slots = (self.last - self.first) as u64 + 1;
        let mut z = 0u32;
        while 1 << z < slots {
            z += 1;
        }
        z - z / 2
    }

    /// `run`, of height `z`, with the siblings of its ends. They are above no slot of the range.
    fn pad(&self, z: u32, run: Run) -> Run {
        let mut nodes = Vec::new();
        let mut start = run.start;
        if start & 1 == 1 {
            start -= 1;
            nodes.push(self.surrogate(z, start));
        }
        append(&mut nodes, &run.nodes);
        if nodes.len() & 1 == 1 {
            nodes.push(self.surrogate(z, start + nodes.len() as u64));
        }
        Run { start, nodes }
    }
}

/// A key generation that can stop and go on later, in another process if need be: all it needs again is
/// the seed, the slots and the nodes made so far.
pub struct Keygen {
    tree: Tree,
    /// The height of `nodes`.
    height: u32,
    nodes: Vec<Value>,
}

impl Keygen {
    /// Starts the key of `seed` over the slots `first..=last`, or goes on from `nodes`, those that
    /// [`Keygen::nodes`] gave. `None` if there is no slot, if there are too many nodes, or if the first one is
    /// not of this key. The others are not checked, and a wrong one makes another root: compare the one of the
    /// key with the one you registered.
    ///
    /// Every key is over `0..=u32::MAX`, except on test networks that say otherwise.
    pub fn new(seed: &Seed, first: u32, last: u32, nodes: Vec<Value>) -> Option<Keygen> {
        let _wipe = WipeStack;
        Keygen::start(seed, first, last, nodes)
    }

    #[inline(never)]
    fn start(seed: &Seed, first: u32, last: u32, nodes: Vec<Value>) -> Option<Keygen> {
        if first > last {
            return None;
        }
        let tree = Tree {
            seed: *seed,
            first,
            last,
        };
        let height = tree.kept();
        if nodes.len() > ((last >> height) - (first >> height)) as usize + 1 {
            return None;
        }
        let at = (first >> height) as u64;
        if !nodes.is_empty()
            && !same(
                &tree.nodes(Engine::detect(), height, at, at + 1)[0],
                &nodes[0],
            )
        {
            return None;
        }
        Some(Keygen {
            tree,
            height,
            nodes,
        })
    }

    /// The nodes made so far. They are not secret. Whoever changes them breaks the key.
    pub fn nodes(&self) -> &[Value] {
        &self.nodes
    }

    /// The nodes left to make, each above up to 65,536 slots.
    pub fn left(&self) -> usize {
        let (first, last) = (
            self.tree.first >> self.height,
            self.tree.last >> self.height,
        );
        (last - first) as usize + 1 - self.nodes.len()
    }

    /// Makes up to `count` nodes more on `threads` threads.
    pub fn advance(&mut self, count: usize, threads: usize) {
        let _wipe = WipeStack;
        let from = (self.tree.first >> self.height) as u64 + self.nodes.len() as u64;
        let left = self.left();
        let to = from + (if count < left { count } else { left }) as u64;
        let engine = Engine::detect();
        if threads <= 1 {
            let step = Tree::step(self.height);
            let mut index = from;
            while index < to {
                let end = if to - index < step { to } else { index + step };
                let nodes = self.tree.nodes(engine, self.height, index, end);
                append(&mut self.nodes, &nodes);
                index = end;
            }
        } else {
            let nodes = parallel::vrf_nodes(engine, threads, &self.tree, self.height, from, to);
            append(&mut self.nodes, &nodes);
        }
    }

    /// The key, `None` if there are nodes left to make.
    pub fn finish(mut self) -> Option<Key> {
        let _wipe = WipeStack;
        self.key()
    }

    #[inline(never)]
    fn key(&mut self) -> Option<Key> {
        if self.left() > 0 {
            return None;
        }
        // Aeneas models `replace`, and not `take`.
        #[expect(clippy::mem_replace_with_default)]
        let nodes = std::mem::replace(&mut self.nodes, Vec::new());
        let tree = Tree {
            seed: self.tree.seed,
            first: self.tree.first,
            last: self.tree.last,
        };
        Some(Key::from_nodes(tree, self.height, nodes))
    }
}

/// A key: the seed, and the tree from one height up.
pub struct Key {
    tree: Tree,
    /// The height of `upper[0]`.
    height: u32,
    /// Every height from `height` to 32: the nodes above slots of the range, and the siblings of the first and
    /// the last one.
    upper: Vec<Run>,
    /// The heights 10 to `height` below node `near_at` of height `height`, if they are at hand.
    near: Vec<Run>,
    near_at: u64,
    engine: Engine,
}

impl Key {
    /// The key whose nodes of height `height` are `nodes`.
    fn from_nodes(tree: Tree, height: u32, nodes: Vec<Value>) -> Key {
        let engine = Engine::detect();
        let start = (tree.first >> height) as u64;
        let mut run = Run { start, nodes };
        let mut upper = Vec::new();
        let mut z = height;
        while z < HEIGHT {
            let padded = tree.pad(z, run);
            run = tree.above(engine, z, &padded);
            upper.push(padded);
            z += 1;
        }
        upper.push(run);
        Key {
            tree,
            height,
            upper,
            near: Vec::new(),
            near_at: 0,
            engine,
        }
    }

    /// The root.
    pub fn root(&self) -> Value {
        self.upper[(HEIGHT - self.height) as usize].node(0)
    }

    /// Hashes the nodes around `slot`, if they are not at hand, so that a proof there is fast. A proof does it
    /// too: it takes most of the time of the first one in each 65,536 slots.
    pub fn prepare(&mut self, slot: u32) {
        let _wipe = WipeStack;
        if slot >= self.tree.first && slot <= self.tree.last {
            self.fill(slot);
        }
    }

    #[inline(never)]
    fn fill(&mut self, slot: u32) {
        let at = (slot >> self.height) as u64;
        if self.height > BATCH_LOG && (self.near.is_empty() || self.near_at != at) {
            self.near = self.tree.batches(self.engine, self.height, at, at + 1);
            self.near_at = at;
        }
    }

    /// The proof of `slot`, whose first 40 bytes are its secret. `None` if the key is not over `slot`.
    pub fn prove(&mut self, slot: u32) -> Option<Proof> {
        let _wipe = WipeStack;
        if slot < self.tree.first || slot > self.tree.last {
            return None;
        }
        Some(self.proof(slot))
    }

    #[inline(never)]
    fn proof(&mut self, slot: u32) -> Proof {
        self.fill(slot);
        let low = if self.height < BATCH_LOG {
            self.height
        } else {
            BATCH_LOG
        };
        let index = (slot >> low) as u64;
        let wanted = (slot as u64 - (index << low)) as usize;
        let (secret, levels) = self.tree.leaves(self.engine, low, index, wanted);
        let mut out = [0; PROOF_LEN];
        out[..VALUE_LEN].copy_from_slice(&secret);
        let mut z = 0;
        while z < HEIGHT {
            let sibling = (slot >> z) as u64 ^ 1;
            let node = if z < low {
                levels[z as usize].node(sibling)
            } else if z < self.height {
                self.near[(z - BATCH_LOG) as usize].node(sibling)
            } else {
                self.upper[(z - self.height) as usize].node(sibling)
            };
            let at = VALUE_LEN * (z as usize + 1);
            out[at..at + VALUE_LEN].copy_from_slice(&node);
            z += 1;
        }
        out
    }

    /// What [`Key::from_bytes`] needs again, but for the seed: the first and the last slot, 4 little-endian
    /// bytes each, and the nodes of one height. It is the cache of leanVM's `lean_vrf`, and not secret.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.tree.first.to_le_bytes());
        out.extend_from_slice(&self.tree.last.to_le_bytes());
        let mut index = (self.tree.first >> self.height) as u64;
        while index <= (self.tree.last >> self.height) as u64 {
            out.extend_from_slice(&self.upper[0].node(index));
            index += 1;
        }
        out
    }

    /// The key of `seed` from what [`Key::to_bytes`] gave. `None` if it is malformed, or if `root` is not the
    /// root, or if the key has no valid proof of its first or its last slot.
    pub fn from_bytes(seed: &Seed, root: &Value, bytes: &[u8]) -> Option<Key> {
        let _wipe = WipeStack;
        Key::read(seed, root, bytes)
    }

    #[inline(never)]
    fn read(seed: &Seed, root: &Value, bytes: &[u8]) -> Option<Key> {
        if bytes.len() < 8 {
            return None;
        }
        let first = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
        let last = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
        if first > last {
            return None;
        }
        let tree = Tree {
            seed: *seed,
            first,
            last,
        };
        let height = tree.kept();
        let count = ((last >> height) - (first >> height)) as usize + 1;
        if bytes.len() - 8 != VALUE_LEN * count {
            return None;
        }
        let mut nodes = Vec::new();
        let mut i = 0;
        while i < count {
            nodes.push(value_at(bytes, 8 + VALUE_LEN * i));
            i += 1;
        }
        let mut key = Key::from_nodes(tree, height, nodes);
        // The proofs below fail for another root too. The root does not pin where the range ends below the first
        // and the last node: they do.
        if !same(&key.root(), root) {
            return None;
        }
        let (a, b) = (key.proof(first), key.proof(last));
        if verify(root, first as u64, &a) && verify(root, last as u64, &b) {
            Some(key)
        } else {
            None
        }
    }
}

fn append(out: &mut Vec<Value>, nodes: &[Value]) {
    let mut i = 0;
    while i < nodes.len() {
        out.push(nodes[i]);
        i += 1;
    }
}

fn same(a: &Value, b: &Value) -> bool {
    let mut i = 0;
    while i < VALUE_LEN {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}
