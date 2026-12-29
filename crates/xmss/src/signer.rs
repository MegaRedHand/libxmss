//! The fast API: the same keys, signatures and verdicts as [`crate::scheme`].

use crate::dispatch::Engine;
use crate::hash::{FRAME, Hash, Message, N, Seed};
pub use crate::lanes::Claim;
use crate::lanes::{Counter, Tree, digest_block, hash_of, level_start};
use crate::parallel;
use crate::scheme::{PublicKey, SIGNATURE_LEN, SecretKey, Signature, assemble, cached, key_values};
use crate::sponge::Sponge;
use crate::tree::HEIGHT;
use crate::wipe::WipeStack;
use crate::wots::{ATTEMPTS, VALUES_LEN, digits};

/// Whether `signature` is a signature of `m` under `public`.
pub fn verify(public: &[u8], m: &[u8], signature: &[u8]) -> bool {
    match Claim::new(public, m, signature) {
        None => false,
        Some(claim) => Engine::detect().verify(&[claim])[0],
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
        append(&mut out, &engine.verify(&claims[i..end]), end - i);
        i = end;
    }
    out
}

fn append(out: &mut Vec<bool>, valid: &[bool; 8], count: usize) {
    let mut k = 0;
    while k < count {
        out.push(valid[k]);
        k += 1;
    }
}

/// A key generation that can stop and go on later, in another process if need be: all it needs again is
/// the seed, `b` and the nodes made so far.
pub struct Keygen {
    pub(crate) seed: Seed,
    b: u32,
    p: Hash,
    pub(crate) prf: [u8; 32],
    nodes: Vec<Hash>,
}

impl Keygen {
    /// Starts the key of `seed` over the leaf indices below `2^b`, or goes on from `nodes`, those that
    /// [`Keygen::nodes`] gave. `None` if `b > 32`, if there are too many nodes, or if the first one is
    /// not of this seed and `b`. The others are not checked, and a wrong one makes another public key. Signing
    /// under both at the same leaf indices lets others forge signatures: for a key that is registered, end with
    /// [`Keygen::finish_registered`].
    ///
    /// One seed makes one key: never use a seed twice, not even with another `b`.
    pub fn new(seed: &Seed, b: u32, nodes: Vec<Hash>) -> Option<Keygen> {
        let _wipe = WipeStack;
        Keygen::start(seed, b, nodes)
    }

    #[inline(never)]
    fn start(seed: &Seed, b: u32, nodes: Vec<Hash>) -> Option<Keygen> {
        if b > HEIGHT || nodes.len() > 1 << (b - cached(b)) {
            return None;
        }
        let (p, prf) = key_values(seed, b);
        if !nodes.is_empty() && root(Engine::detect(), &p, seed, cached(b), 0) != nodes[0] {
            return None;
        }
        Some(Keygen {
            seed: *seed,
            b,
            p,
            prf,
            nodes,
        })
    }

    /// The nodes made so far. They are not secret. Whoever changes them breaks the key.
    pub fn nodes(&self) -> &[Hash] {
        &self.nodes
    }

    /// The nodes left to make, each the root of up to 1,024 one-time keys.
    pub fn left(&self) -> usize {
        (1 << (self.b - cached(self.b))) - self.nodes.len()
    }

    /// Makes up to `count` nodes more on `threads` threads.
    pub fn advance(&mut self, count: usize, threads: usize) {
        let _wipe = WipeStack;
        let from = self.nodes.len() as u32;
        let left = self.left();
        let to = from + (if count < left { count } else { left }) as u32;
        let engine = Engine::detect();
        let height = cached(self.b);
        if threads <= 1 {
            let mut j = from;
            while j < to {
                self.nodes
                    .push(root(engine, &self.p, &self.seed, height, j));
                j += 1;
            }
        } else {
            let (p, seed) = (&self.p, &self.seed);
            let nodes = parallel::roots(engine, threads, p, seed, height, from, to);
            let mut i = 0;
            while i < nodes.len() {
                self.nodes.push(nodes[i]);
                i += 1;
            }
        }
    }

    /// The public key and a signer, `None` if there are nodes left to make.
    ///
    /// `next_leaf` is 0 for a key that never signed. For any other it is the last
    /// [`Signer::next_leaf`] that was stored: see [`Signer::new`].
    ///
    /// For a key made before, use [`Keygen::finish_registered`].
    pub fn finish(mut self, next_leaf: u64) -> Option<(PublicKey, Signer)> {
        let _wipe = WipeStack;
        self.signer(next_leaf)
    }

    /// The signer of a key made before, whose registered public key is `public`: `None` if the nodes make
    /// another key, or if there are nodes left to make. `public` must not come from where the nodes were stored.
    ///
    /// `next_leaf` is the last [`Signer::next_leaf`] that was stored: see [`Signer::new`].
    pub fn finish_registered(mut self, public: &PublicKey, next_leaf: u64) -> Option<Signer> {
        let _wipe = WipeStack;
        self.registered(public, next_leaf)
    }

    // Holds a signer, so not in the frame of the function that wipes the stack.
    #[inline(never)]
    fn registered(&mut self, public: &PublicKey, next_leaf: u64) -> Option<Signer> {
        match self.signer(next_leaf) {
            None => None,
            Some((made, signer)) => {
                if made == *public {
                    Some(signer)
                } else {
                    None
                }
            }
        }
    }

    #[inline(never)]
    fn signer(&mut self, next_leaf: u64) -> Option<(PublicKey, Signer)> {
        if self.left() > 0 {
            return None;
        }
        // Aeneas models `replace`, and not `take`.
        #[expect(clippy::mem_replace_with_default)]
        let nodes = std::mem::replace(&mut self.nodes, Vec::new());
        let (public, key) = assemble(&self.seed, self.b, self.p, self.prf, nodes);
        Some((public, Signer::new(key, next_leaf)))
    }
}

/// Node `j` of level `height`.
#[inline(never)]
pub(crate) fn root(engine: Engine, p: &Hash, seed: &Seed, height: u32, j: u32) -> Hash {
    let mut tree = Box::new([[0; 3]; 2048]);
    engine.subtree(p, seed, j << height, height, &mut tree);
    hash_of(&tree[level_start(height)])
}

/// Why [`Signer::sign`] gave no signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The key does not hold this leaf index.
    OutOfRange,
    /// This leaf index is below [`Signer::next_leaf`]: it may have signed another message.
    Used,
    /// No randomizer was found in `2^32` attempts. It happens with a probability below `2^-1000`.
    NoRandomizer,
}

/// A secret key that signs, and refuses to use a leaf index twice.
pub struct Signer {
    key: SecretKey,
    /// The leaf indices below this one count as used.
    next: u64,
    /// The levels above the leaves `first..first + 1024`, if `first` is set.
    tree: Box<Tree>,
    first: Option<u32>,
    engine: Engine,
    threads: usize,
}

impl Signer {
    /// Signs with `key` at the leaf indices from `next_leaf` on.
    ///
    /// The caller must store [`Signer::next_leaf`] before a signature leaves the machine, and give it
    /// back here. A leaf index that signs two different messages lets others forge signatures.
    pub fn new(key: SecretKey, next_leaf: u64) -> Signer {
        Signer {
            key,
            next: next_leaf,
            tree: Box::new([[0; 3]; 2048]),
            first: None,
            engine: Engine::detect(),
            threads: 1,
        }
    }

    /// Uses `threads` threads to look for randomizers.
    pub fn with_threads(mut self, threads: usize) -> Signer {
        self.threads = threads;
        self
    }

    /// The least leaf index not used yet.
    pub fn next_leaf(&self) -> u64 {
        self.next
    }

    /// Hashes the one-time keys around leaf index `e`, if they are not at hand, so that signing there is
    /// fast. Signing does it too: it takes most of the time of the first signature in each 1,024.
    pub fn prepare(&mut self, e: u32) {
        let _wipe = WipeStack;
        if (e as u64) < 1 << self.key.b {
            self.fill(e);
        }
    }

    #[inline(never)]
    fn fill(&mut self, e: u32) {
        let height = cached(self.key.b);
        let first = (e >> height) << height;
        let ready = match self.first {
            None => false,
            Some(at) => at == first,
        };
        if !ready {
            self.first = None;
            let (p, seed) = (&self.key.p, &self.key.seed);
            self.engine.subtree(p, seed, first, height, &mut self.tree);
            self.first = Some(first);
        }
    }

    /// The signature of `m` at leaf index `e`, which then counts as used, with every one below it.
    pub fn sign(&mut self, e: u32, m: &Message) -> Result<Signature, Refused> {
        let _wipe = WipeStack;
        if e as u64 >= 1 << self.key.b {
            return Err(Refused::OutOfRange);
        }
        if (e as u64) < self.next {
            return Err(Refused::Used);
        }
        self.next = e as u64 + 1;
        match self.signature(e, m) {
            None => Err(Refused::NoRandomizer),
            Some(signature) => Ok(signature),
        }
    }

    /// The signature of `m` at a leaf index that may be used already. It is safe only if `m` is the one
    /// message ever signed there: it then gives the same signature again.
    pub fn sign_again_at_used_leaf(&mut self, e: u32, m: &Message) -> Result<Signature, Refused> {
        let _wipe = WipeStack;
        if e as u64 >= 1 << self.key.b {
            return Err(Refused::OutOfRange);
        }
        if e as u64 >= self.next {
            self.next = e as u64 + 1;
        }
        match self.signature(e, m) {
            None => Err(Refused::NoRandomizer),
            Some(signature) => Ok(signature),
        }
    }

    /// The specification's signature, whatever was signed before. `e` is below `2^b`.
    #[inline(never)]
    fn signature(&mut self, e: u32, m: &Message) -> Option<Signature> {
        self.fill(e);
        let key = &self.key;
        let first: Hash = Sponge::new()
            .absorb(&key.prf)
            .absorb(&key.p)
            .absorb(&FRAME)
            .absorb(m)
            .absorb(&e.to_be_bytes())
            .keccak256();
        let block = digest_block(&key.p, &key.root, m, e);
        let counter = Counter::new(&first);
        let c = if self.threads <= 1 {
            self.engine.search(&block, counter, 0, ATTEMPTS)
        } else {
            parallel::search(self.engine, self.threads, &block, counter, ATTEMPTS)
        };
        if c == ATTEMPTS {
            return None;
        }
        let r = hash_of(&counter.plus(c));
        let x = digits(&key.p, &key.root, e, m, &r);
        let mut out = [0; SIGNATURE_LEN];
        out[..4].copy_from_slice(&e.to_be_bytes());
        out[4..4 + N].copy_from_slice(&r);
        out[4 + N..4 + N + VALUES_LEN].copy_from_slice(&self.engine.open(&key.p, &key.seed, e, &x));
        write_path(key, &self.tree, e, &mut out);
        Some(out)
    }
}

/// Writes the siblings of the nodes above leaf `e` at the end of a signature. `tree` holds the levels
/// above the leaves around `e`.
fn write_path(key: &SecretKey, tree: &Tree, e: u32, out: &mut Signature) {
    let c = cached(key.b);
    let at = 4 + N + VALUES_LEN;
    let mut z = 0;
    while z < c {
        let first = (e >> c) << (c - z);
        let i = level_start(z) + ((e >> z) ^ 1) as usize - first as usize;
        let place = at + N * z as usize;
        out[place..place + N].copy_from_slice(&hash_of(&tree[i]));
        z += 1;
    }
    while z < HEIGHT {
        let sibling = key.upper[(z - c) as usize][((e >> z) ^ 1) as usize];
        let place = at + N * z as usize;
        out[place..place + N].copy_from_slice(&sibling);
        z += 1;
    }
}
