"""Plants bugs one at a time, in the Rust, in its Lean model and in the models of the vector
instructions, and fails if the check that should notice one does not.

Usage: python3 -I scripts/planted_bugs.py [rust] [proof] [instructions] [kraken]
       (from verification/; all by default)

* `rust`: a bug in crates/xmss/src must make the tests of the crate fail. The ones in a kernel that
  this CPU cannot run are not tried.
* `proof`: a bug in a model must make a module of the proofs fail, the one with the theorem about
  the changed definition. Only what that module needs is built.
* `instructions`: a bug in the model of an instruction must differ from this computer's CPU.
* `kraken`: a bug in our models of the x86-64 vector instructions must make `make kraken-crosscheck` fail.

Each check must also pass without any bug, or its failures would mean nothing. Works on a copy of
the checkout, uncommitted changes included, in a temporary directory.
"""
import os
import pathlib
import platform
import re
import shutil
import signal
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
SRC = "crates/xmss/src"
LEAN = "verification/lean"
X86_64 = "verification/x86_64"
FUNS = "Libxmss/Code/Funs.lean"
INSTRUCTIONS = "Libxmss/Code/FunsExternal.lean"
CROSSCHECK = "verification/kraken-crosscheck"
LANES = f"{X86_64}/Libxmss/Code/Lanes64.lean"
TIMEOUT = 900

# (what, file, text, replacement). The text must be there exactly once.
RUST = [
    ("keccak: ρ rotates a lane by 45, not 44", f"{SRC}/keccak.rs", "rotate_left(44)", "rotate_left(45)"),
    ("keccak: θ forgets a rotation", f"{SRC}/keccak.rs", "c3 ^ c0.rotate_left(1)", "c3 ^ c0"),
    ("keccak: χ negates the other lane", f"{SRC}/keccak.rs", "(!b6 & b7)", "(b6 & !b7)"),
    ("keccak: a bit of the last round constant", f"{SRC}/keccak.rs", "0x8000_0000_8000_8008",
     "0x8000_0000_8000_8009"),
    ("keccak: 23 rounds", f"{SRC}/keccak.rs", "while i < 24", "while i < 23"),
    ("sponge: Keccak-256 pads as SHA3-256", f"{SRC}/sponge.rs", "pad(0x01)", "pad(0x06)"),
    ("sponge: SHAKE256 pads as Keccak-256", f"{SRC}/sponge.rs", "pad(0x1f)", "pad(0x01)"),
    ("sponge: the last padding byte is one early", f"{SRC}/sponge.rs", "RATE - 1, 0x80", "RATE - 2, 0x80"),
    ("sponge: a full block is not absorbed", f"{SRC}/sponge.rs",
     "keccak_f(&self.state);\n                self.at = 0;\n            }\n            i += 1;",
     "self.state;\n                self.at = 0;\n            }\n            i += 1;"),
    ("sponge: the second block of output repeats the first", f"{SRC}/sponge.rs",
     "keccak_f(&self.state);\n                self.at = 0;\n            }\n            out[i]",
     "self.state;\n                self.at = 0;\n            }\n            out[i]"),
    ("hash: the type of an address is one byte early", f"{SRC}/hash.rs", "0, 0, kind, k[0]", "0, kind, 0, k[0]"),
    ("hash: the last two words of an address are swapped", f"{SRC}/hash.rs",
     "k[3], a[0], a[1], a[2], a[3], b[0],\n        b[1], b[2], b[3],",
     "k[3], b[0], b[1], b[2], b[3], a[0],\n        a[1], a[2], a[3],"),
    ("wots: the digits of a byte are reversed", f"{SRC}/wots.rs", "(6 - 2 * (i % 4) as u32)",
     "(2 * (i % 4) as u32)"),
    ("wots: the chains of a leaf are one step short", f"{SRC}/wots.rs", "0, W - 1)", "0, W - 2)"),
    ("wots: the verifier's chains start one step late", f"{SRC}/wots.rs", "x[i], W - 1)", "x[i] + 1, W - 1)"),
    ("wots: the signer's chains are one step short", f"{SRC}/wots.rs", "0, x[i])", "0, x[i].saturating_sub(1))"),
    ("wots: the address of a chain has no step", f"{SRC}/wots.rs", "i as u32, j as u32)", "i as u32, 0)"),
    ("wots: the chain secrets are at leaf 0", f"{SRC}/wots.rs", "address(WOTS_PRF, e,", "address(WOTS_PRF, 0 * e,"),
    ("wots: another target sum", f"{SRC}/wots.rs", "TARGET_SUM: u32 = 160", "TARGET_SUM: u32 = 161"),
    ("wots: the verifier does not check the sum", f"{SRC}/wots.rs", "if !is_codeword(&x) {",
     "if !is_codeword(&x) && x[0] > 3 {"),
    ("wots: the increment drops the carry", f"{SRC}/wots.rs", "        r[i] = 0;\n", "        r[i] = 0;\n        i = 0;\n"),
    ("wots: the increment stops one value early", f"{SRC}/wots.rs", "r[i] < 255", "r[i] < 254"),
    ("wots: the increment wraps to 1", f"{SRC}/wots.rs", "        r[i] = 0;\n", "        r[i] = 1;\n"),
    ("tree: the children are swapped", f"{SRC}/tree.rs", "index & 1 == 0", "index & 1 == 1"),
    ("tree: a node's address has the level of its children", f"{SRC}/tree.rs", "node(p, z, first + j as u32",
     "node(p, z - 1, first + j as u32"),
    ("tree: the index of a node starts at 0", f"{SRC}/tree.rs", "first + j as u32", "j as u32 + 0 * first"),
    ("tree: a node hashes one child twice", f"{SRC}/tree.rs", "&low[2 * j + 1]", "&low[2 * j]"),
    ("tree: the surrogate is of node 0", f"{SRC}/tree.rs", "address(SURROGATE, 0, z, 1)", "address(SURROGATE, 0, z, 0)"),
    ("scheme: the key binds 2^b, not the last leaf index", f"{SRC}/scheme.rs", "((1u64 << b) - 1) as u32",
     "(1u64 << b) as u32"),
    ("scheme: a surrogate of the level above", f"{SRC}/scheme.rs", "surrogate(p, seed, z);\n        z += 1;",
     "surrogate(p, seed, z + 1);\n        z += 1;"),
    ("scheme: one leaf index too many", f"{SRC}/scheme.rs", "e as u64 >= 1u64 << key.b", "e as u64 > 1u64 << key.b"),
    ("scheme: a path has the node, not its sibling", f"{SRC}/scheme.rs", "(((e >> z) ^ 1) - (first >> z))",
     "((e >> z) - (first >> z))"),
    ("scheme: the randomizer does not depend on the leaf", f"{SRC}/scheme.rs",
     ".absorb(m)\n        .absorb(&e.to_be_bytes())", ".absorb(m)\n        .absorb(&[0; 4])"),
    ("scheme: longer public keys", f"{SRC}/scheme.rs", "public.len() != PUBLIC_KEY_LEN", "public.len() < PUBLIC_KEY_LEN"),
    ("scheme: shorter messages", f"{SRC}/scheme.rs", "m.len() != MESSAGE_LEN", "m.len() > MESSAGE_LEN"),
    ("scheme: longer signatures", f"{SRC}/scheme.rs", "signature.len() != SIGNATURE_LEN", "signature.len() < SIGNATURE_LEN"),
    ("kernels: 22 rounds", f"{SRC}/kernels/mod.rs", "rounds(state, 24)", "rounds(state, 22)"),
    ("kernels: a round has the constant of the one before", f"{SRC}/kernels/mod.rs", "RC[i + 1]", "RC[i]"),
    ("kernels: a round returns another column's parity", f"{SRC}/kernels/mod.rs",
     "[c0, c1, c2, c3, c4]", "[c0, c1, c2, c3, c3]"),
    ("kernels: a rotation right by one more than its rotation left", f"{SRC}/kernels/mod.rs",
     "let b0 = S::xor_rotate::<28, 36>(a[3], d3)", "let b0 = S::xor_rotate::<28, 37>(a[3], d3)"),
    ("kernels: the round in registers takes a lane from another place", f"{SRC}/kernels/mod.rs",
     "let b7 = S::xor_rotate::<3, 61>(a[10], d0)", "let b7 = S::xor_rotate::<3, 61>(a[11], d0)"),
    ("kernels: 22 rounds in registers", f"{SRC}/kernels/mod.rs", "rounds_in_registers(state, 23)",
     "rounds_in_registers(state, 22)"),
    ("kernels: the last round of a hash has the constant before", f"{SRC}/kernels/mod.rs", "RC[23]", "RC[22]"),
    ("kernels: a rotation in the last round of a hash", f"{SRC}/kernels/mod.rs",
     "<14, 50>(a[24], d4);\n    [", "<15, 49>(a[24], d4);\n    ["),
    ("neon: χ negates the other lane", f"{SRC}/kernels/neon.rs", "vbcaxq_u64(a, c, b)", "vbcaxq_u64(a, b, c)"),
    ("neon: a shift right is one to the left", f"{SRC}/kernels/neon.rs", "-(n as i64)", "n as i64"),
    ("neon: both states read the first", f"{SRC}/kernels/neon.rs", "vgetq_lane_u64::<1>", "vgetq_lane_u64::<0>"),
    ("avx2: a rotation loses its lowest bit", f"{SRC}/kernels/avx2.rs", "srli_epi64::<63>", "srli_epi64::<62>"),
    ("avx2: χ negates the other lane", f"{SRC}/kernels/avx2.rs", "andnot_si256(b, c)", "andnot_si256(c, b)"),
    ("avx2: the last state reads the third", f"{SRC}/kernels/avx2.rs", "extract_epi64::<3>", "extract_epi64::<2>"),
    ("avx512: another truth table for χ", f"{SRC}/kernels/avx512.rs", "0xd2", "0xb4"),
    ("avx512: another truth table for θ", f"{SRC}/kernels/avx512.rs", "0x96", "0x69"),
    ("avx512: the upper states read the lower ones", f"{SRC}/kernels/avx512.rs", "if k < 4", "if k < 5"),
    ("lanes: the words of a chain's address are swapped", f"{SRC}/lanes.rs",
     "S::shl(i, 16), S::shl(j, 48)", "S::shl(j, 16), S::shl(i, 48)"),
    ("lanes: a chain step pads one byte late", f"{SRC}/lanes.rs", "S::shl(v[2], 16), S::splat(1 << 48)",
     "S::shl(v[2], 16), S::splat(1 << 56)"),
    ("lanes: the secrets are padded as Keccak-256", f"{SRC}/lanes.rs", "(0x1f << 16)", "(0x01 << 16)"),
    ("lanes: the odd secrets start 4 bytes early", f"{SRC}/lanes.rs", "S::shr(c, 32),\n        ]",
     "low_half(c),\n        ]"),
    ("lanes: a leaf's message is padded one byte late", f"{SRC}/lanes.rs", "message[205] = S::splat(1 << 16)",
     "message[205] = S::splat(1 << 24)"),
    ("lanes: a chain end loses its last bytes in the leaf", f"{SRC}/lanes.rs",
     "S::xor(words[i + 3], S::shr(v[2], 64 - n))", "words[i + 3]"),
    ("lanes: the second of two chains has the first one's address", f"{SRC}/lanes.rs",
     "swap(i as u32 + 1)", "swap(i as u32)"),
    ("lanes: the children are swapped", f"{SRC}/lanes.rs", "z, index, &left, &right)", "z, index, &right, &left)"),
    ("lanes: the address of a node has no index", f"{SRC}/lanes.rs", "prefix(p, TREE, zero, z, j)",
     "prefix(p, TREE, zero, z, S::xor(j, j))"),
    ("lanes: every lane writes the first state's node", f"{SRC}/lanes.rs", "tree[at + k] = lane(v, k)",
     "tree[at + k] = lane(v, 0)"),
    ("lanes: a level reads its children one after another", f"{SRC}/lanes.rs", "tree[at + 2 * k]", "tree[at + k]"),
    ("lanes: the sum of digits leaves out the last word", f"{SRC}/lanes.rs", " + digit_sums(w[2])", ""),
    ("lanes: the search looks for another sum", f"{SRC}/lanes.rs", "!= 160", "!= 161"),
    ("lanes: a counter drops the first carry", f"{SRC}/lanes.rs", "wrapping_add(carry as u64)", "wrapping_add(0)"),
    ("lanes: a counter's second carry forgets the middle", f"{SRC}/lanes.rs", "carry && middle == 0", "carry"),
    ("lanes: the search skips a randomizer after each block", f"{SRC}/lanes.rs", "c += k as u64;",
     "c += k as u64 + !found as u64;"),
    ("lanes: the search returns the last codeword of a block", f"{SRC}/lanes.rs",
     "    let mut k = 0;\n    while k < S::WIDTH && digit_sum(&lane(d, k)) != 160 {\n        k += 1;\n    }\n    k\n",
     "    let mut k = S::WIDTH;\n    while k > 0 && digit_sum(&lane(d, k - 1)) != 160 {\n        k -= 1;\n    }\n"
     "    if k == 0 { S::WIDTH } else { k - 1 }\n"),
    ("lanes: the search returns a randomizer past its range", f"{SRC}/lanes.rs", "if c < to { c } else { to }", "c"),
    ("lanes: a chain takes one step too many", f"{SRC}/lanes.rs", "j < c.to[i]", "j <= c.to[i]"),
    ("lanes: an unused lane overwrites a chain", f"{SRC}/lanes.rs", "while k < g.count", "while k < S::WIDTH"),
    ("lanes: every chain is of the first key", f"{SRC}/lanes.rs", "keys[i / V]", "keys[0 * i]"),
    ("lanes: the right child is always the sibling", f"{SRC}/lanes.rs", "S::chi(b[1], keep, x[1])", "b[1]"),
    ("lanes: a path is climbed on the wrong side", f"{SRC}/lanes.rs", "index & 1 == 0", "index & 1 == 1"),
    ("lanes: the verifier does not check the sum", f"{SRC}/lanes.rs", "if digit_sum(&w) == 160", "if digit_sum(&w) > 0"),
    ("lanes: the verifier compares two words of the root", f"{SRC}/lanes.rs", " && a[2] == b[2]", ""),
    ("lanes: every claim leads to the first one's root", f"{SRC}/lanes.rs", "out[k] = lane(&v, k)",
     "out[k] = lane(&v, 0)"),
    ("lanes: longer public keys", f"{SRC}/lanes.rs", "public.len() != PUBLIC_KEY_LEN", "public.len() < PUBLIC_KEY_LEN"),
    ("signer: the cache of a later block serves an earlier one", f"{SRC}/signer.rs", "at == first", "at >= first"),
    ("signer: a leaf index can sign again", f"{SRC}/signer.rs", "self.next = e as u64 + 1;\n        match",
     "self.next = e as u64;\n        match"),
    ("signer: signing again does not use up the leaf index", f"{SRC}/signer.rs",
     "self.next = e as u64 + 1;\n        }", "self.next = e as u64;\n        }"),
    ("signer: signing again frees the leaf indices above", f"{SRC}/signer.rs", "if e as u64 >= self.next",
     "if e as u64 != self.next"),
    ("signer: a signer forgets the leaf indices used before", f"{SRC}/signer.rs", "next: next_leaf", "next: 0 * next_leaf"),
    ("signer: a key made again forgets the leaf indices used before", f"{SRC}/signer.rs",
     "Signer::new(key, next_leaf)", "Signer::new(key, 0 * next_leaf)"),
    ("signer: the signer is compared where the stack is not wiped", f"{SRC}/signer.rs",
     "#[inline(never)]\n    fn registered", "#[inline(always)]\n    fn registered"),
    ("signer: a key that is not the registered one signs", f"{SRC}/signer.rs", "if made == *public {",
     "if made == *public || made != *public {"),
    ("signer: the nodes of another key are accepted", f"{SRC}/signer.rs", "if !nodes.is_empty() &&", "if false &&"),
    ("dispatch: more claims than lanes", f"{SRC}/dispatch.rs", "claims.len() > self.width()", "claims.len() > 8"),
    ("signer: a path has the node, not its sibling", f"{SRC}/signer.rs", "((e >> z) ^ 1) as usize - first",
     "(e >> z) as usize - first"),
    ("signer: a resumed key makes the first nodes again", f"{SRC}/signer.rs", "let from = self.nodes.len() as u32",
     "let from = 0 * self.nodes.len() as u32"),
    ("signer: an unfinished key", f"{SRC}/signer.rs", "if self.left() > 0", "if self.left() > 1"),
    ("signer: too many nodes", f"{SRC}/signer.rs", "nodes.len() > 1 << (b - cached(b))",
     "nodes.len() > 2 << (b - cached(b))"),
    ("parallel: a later randomizer replaces the least one", f"{SRC}/parallel.rs", "least.fetch_min(c,", "least.store(c,"),
    ("parallel: the last randomizer of a range is skipped", f"{SRC}/parallel.rs", "from + STEP }", "from + STEP - 1 }"),
    ("parallel: the threads make the same nodes", f"{SRC}/parallel.rs", "height, j as u32", "height, from"),
    ("parallel: a thread that does not start is a panic", f"{SRC}/parallel.rs",
     "if thread::Builder::new().spawn_scoped(scope, wiped).is_err() {\n                break;\n            }",
     "thread::Builder::new().spawn_scoped(scope, wiped).unwrap();"),
    ("parallel: the calling thread does not work", f"{SRC}/parallel.rs", "        wiped();\n", ""),
    ("wipe: an operation leaves its stack", f"{SRC}/wipe.rs", "        wipe_stack();\n", ""),
    ("wipe: the seed of a key stays", f"{SRC}/wipe.rs", "for SecretKey {\n    fn drop(&mut self) {\n        wipe(&mut self.seed);",
     "for SecretKey {\n    fn drop(&mut self) {"),
    ("wipe: the randomizers' secret of a key stays", f"{SRC}/wipe.rs",
     "wipe(&mut self.prf);\n    }\n}\n\nimpl Drop for Keygen", "}\n}\n\nimpl Drop for Keygen"),
    ("wipe: the seed of a leanVRF key stays", f"{SRC}/wipe.rs",
     "for Tree {\n    fn drop(&mut self) {\n        wipe(&mut self.seed);",
     "for Tree {\n    fn drop(&mut self) {"),
    ("vrf: another domain for the leaves", f"{SRC}/vrf_lanes.rs", "*b\"VRF_LEAF", "*b\"VRF_LEAK"),
    ("vrf: a hash is padded as SHA3", f"{SRC}/vrf_lanes.rs", "FIRST: u64 = 0x1f", "FIRST: u64 = 0x06"),
    ("vrf: the secrets lose a byte of the seed", f"{SRC}/vrf_lanes.rs", "S::splat((seed[0] >> 48)",
     "S::splat((seed[0] >> 56)"),
    ("vrf: a block gives one word of its capacity", f"{SRC}/vrf_lanes.rs", "RATE_WORDS: usize = 17",
     "RATE_WORDS: usize = 18"),
    ("vrf: every lane has the first batch", f"{SRC}/vrf_lanes.rs", "x[k] = first + k as u64", "x[k] = first"),
    ("vrf: the leaves of a root have the slots of the first batch", f"{SRC}/vrf_lanes.rs",
     "S::xor(base, S::splat(j as u64))", "S::splat(j as u64)"),
    ("vrf: the children in the stack are swapped", f"{SRC}/vrf_lanes.rs", "nodes(&stack[z], &v)", "nodes(&v, &stack[z])"),
    ("vrf: another slot's secret", f"{SRC}/vrf_lanes.rs", "own[skip + wanted]", "own[wanted]"),
    ("vrf: a pair hashes one child twice", f"{SRC}/vrf_lanes.rs", "2 * j + 1)", "2 * j)"),
    ("vrf: a proof is climbed on the wrong side", f"{SRC}/vrf_lanes.rs", "(claim.slot >> z) & 1 == 0",
     "(claim.slot >> z) & 1 == 1"),
    ("vrf: 31 levels", f"{SRC}/vrf_lanes.rs", "while z < 32", "while z < 31"),
    ("vrf: the verifier leaves out a word of the root", f"{SRC}/vrf_lanes.rs", " && x[3] == y[3]", ""),
    ("vrf: the verifier forgets the slot's high bits", f"{SRC}/vrf_lanes.rs", "slots[k] = claim.slot",
     "slots[k] = claim.slot & 0xffff_ffff"),
    ("vrf: longer proofs", f"{SRC}/vrf_lanes.rs", "proof.len() != PROOF_LEN", "proof.len() < PROOF_LEN"),
    ("vrf: more claims than lanes", f"{SRC}/dispatch.rs", "self.width() < claims.len()", "claims.len() > 8"),
    ("vrf: a batch gives the first verdict to all", f"{SRC}/vrf.rs", "out.push(valid[k])", "out.push(valid[0])"),
    ("vrf: the slot after the last has a secret", f"{SRC}/vrf.rs", "index > self.last as u64 >> z",
     "index > (self.last as u64 >> z) + 1"),
    ("vrf: a surrogate has the height above", f"{SRC}/vrf.rs", "&[z as u8]", "&[z as u8 + 1]"),
    ("vrf: a batch at an end of the range is whole", f"{SRC}/vrf.rs", "index << z >= self.first as u64 && ", ""),
    ("vrf: a resumed key makes the first nodes again", f"{SRC}/vrf.rs", "self.height) as u64 + self.nodes.len() as u64",
     "self.height) as u64"),
    ("vrf: the nodes of another key are accepted", f"{SRC}/vrf.rs", "if !nodes.is_empty()\n", "if false\n"),
    ("vrf: an unfinished key", f"{SRC}/vrf.rs", "if self.left() > 0", "if self.left() > 1"),
    ("vrf: the nodes at hand serve every slot", f"{SRC}/vrf.rs", " || self.near_at != at", ""),
    ("vrf: a proof has the node, not its sibling", f"{SRC}/vrf.rs", "(slot >> z) as u64 ^ 1", "(slot >> z) as u64"),
    ("vrf: a proof for the slot after the last", f"{SRC}/vrf.rs", "slot < self.tree.first || slot > self.tree.last",
     "slot < self.tree.first"),
    # A cache of another root is only in PROOF: the proofs of its first and last slot refuse it too.
    ("vrf: a cache whose first proof is not checked", f"{SRC}/vrf.rs", "verify(root, first as u64, &a) && ", ""),
    ("vrf: a cache whose last proof is not checked", f"{SRC}/vrf.rs", " && verify(root, last as u64, &b)", ""),
    ("parallel: the threads make the same nodes of leanVRF", f"{SRC}/parallel.rs", "let at = (start - from) as usize",
     "let at = 0"),
]
# (what, module that must fail, definition with the bug, text, replacement). The text must be in the
# definition exactly once.
PROOF = [
    ("keccak: ρ rotates a lane by 45, not 44", "Keccak", "keccak.round",
     "rotate_left i45 44#u32", "rotate_left i45 45#u32"),
    ("keccak: 23 rounds", "Keccak", "keccak.keccak_f_loop", "24#usize", "23#usize"),
    ("sponge: Keccak-256 pads as SHA3-256", "Hash", "sponge.Sponge.keccak256", "1#u8", "6#u8"),
    ("sponge: SHAKE256 pads as Keccak-256", "Hash", "sponge.Sponge.shake256", "31#u8", "1#u8"),
    ("hash: the last two words of an address are swapped", "Hash", "hash.address",
     "i3, i4, i5, i6, i7, i8, i9, i10, i11", "i3, i8, i9, i10, i11, i4, i5, i6, i7"),
    ("wots: the digits of a byte are reversed", "Wots.Digits", "wots.digits_loop", "i2 >>> i6", "i2 >>> i5"),
    ("wots: the chains of a leaf are one step short", "Wots", "wots.leaf_loop", "a 0#u8 i2", "a 1#u8 i2"),
    ("wots: another target sum", "Wots", "wots.TARGET_SUM", "160#u32", "161#u32"),
    ("wots: the increment drops the carry", "Wots.Randomizer", "wots.increment_loop",
     "wots.increment_loop a i1", "ok a"),
    ("wots: the search stops after 2^31 attempts", "Wots", "wots.ATTEMPTS", "32#i32", "31#i32"),
    ("tree: the children are swapped", "Verify", "tree.climb_loop", "if i2 = 0#u32", "if i2 = 1#u32"),
    ("tree: the surrogate is of node 0", "Keygen", "tree.surrogate", "z 1#u32", "z 0#u32"),
    # Not in RUST: the test of the bound would hash 2^33 one-time keys before it fails.
    ("scheme: keys over 2^33 leaf indices", "Keygen", "scheme.make_key", "tree.HEIGHT", "33#u32"),
    ("scheme: one leaf index too many", "Sign", "scheme.signature", "i >= i1", "i > i1"),
    ("scheme: longer public keys", "Verify", "scheme.verify", "i != i1", "i < i1"),
    ("scheme: shorter messages", "Verify", "scheme.verify", "i2 != hash", "i2 > hash"),

    ("neon: a shift right is one to the left", "Lanes.Neon",
     "core.core_arch.arm_shared.neon.uint64x2_t.Insts.LibxmssKernelsLane.shr", "-. i", "ok i"),
    ("neon: χ negates the other lane", "Lanes.Neon",
     "core.core_arch.arm_shared.neon.uint64x2_t.Insts.LibxmssKernelsLane.chi", "vbcaxq_u64 a c b", "vbcaxq_u64 a b c"),
    ("kernels: the last round of a hash has the constant before", "Lanes.Permute", "kernels.last_round",
     "keccak.RC 23#usize", "keccak.RC 22#usize"),
    ("kernels: a round leaves a row out of a parity", "Lanes.Permute", "kernels.round",
     "let c0 ← LaneInst.xor e0 e01", "let c0 ← LaneInst.xor e0 e0"),
    ("kernels: the second state is not the round's input", "Lanes.Permute", "kernels.rounds_loop",
     "kernels.round LaneInst b1 c1 i3 a", "kernels.round LaneInst b c1 i3 a"),
    ("kernels: 22 rounds in registers", "Lanes.Permute", "kernels.permute_first_of_many",
     "LaneInst state 23#usize", "LaneInst state 22#usize"),
    ("kernels: the round in registers has the constant of the next one", "Lanes.Permute",
     "kernels.rounds_in_registers_loop", "LaneInst a i1", "LaneInst a 1#u64"),
    ("lanes: a chain step pads one byte late", "Lanes.Hash.Chain", "lanes.chain_block",
     "1#u64 <<< 48#i32", "1#u64 <<< 56#i32"),
    ("lanes: a node loses two bytes of its right child", "Lanes.Hash.Node", "lanes.nodes",
     "shl t16 48#u32", "shl t16 56#u32"),
    ("lanes: a leaf's message is padded one word early", "Lanes.Hash.Message", "lanes.leaf_message",
     "205#usize", "204#usize"),
    ("lanes: the secrets are padded as Keccak-256", "Lanes.Hash.Secrets", "lanes.secrets", "31#u64", "1#u64"),
    ("lanes: every lane writes the first state's node", "Lanes.Subtree.Levels", "lanes.scatter_loop",
     "kernelsLaneInst v k", "kernelsLaneInst v 0#usize"),
    ("lanes: a level reads its children one after another", "Lanes.Subtree.Levels", "lanes.gather_loop",
     "2#usize * k", "1#usize * k"),
    ("lanes: the sum of digits leaves out the last word", "Lanes.Search.DigitSum", "lanes.digit_sum",
     "i4 + i6", "i4 + 0#u64"),
    ("lanes: a counter's second carry forgets the middle", "Lanes.Search.Counter", "lanes.Counter.plus",
     "ok (middle = 0#u64)", "ok true"),
    ("lanes: the search looks for another sum", "Lanes.Search", "lanes.first_codeword_loop", "160#u64", "161#u64"),
    ("lanes: the search returns a randomizer past its range", "Lanes.Search", "lanes.search",
     "else ok «to»", "else ok c"),
    ("lanes: a chain takes one step too many", "Lanes.Chains.Group", "lanes.group_loop", "j < i4", "j <= i4"),
    ("lanes: every chain is of the first key", "Lanes.Chains.Steps", "lanes.load_group_loop",
     "keys i2", "keys 0#usize"),
    ("lanes: the right child is always the sibling", "Lanes.Verify.Climb", "lanes.order",
     "chi t1 keep t9", "chi t1 keep t1"),
    ("lanes: a path is climbed on the wrong side", "Lanes.Verify.Climb", "lanes.climb_level_loop",
     "i2 = 0#u32", "i2 = 1#u32"),
    ("lanes: the verifier does not check the sum", "Lanes.Verify.Chains", "lanes.verify_loop0",
     "if i = 160#u64", "if i > 0#u64"),
    ("lanes: the verifier compares two words of the root", "Lanes.Verify.Chains", "lanes.same",
     "ok (i4 = i5)", "ok true"),
    ("lanes: the second of two chains has the first one's address", "Lanes.Subtree.Leaves",
     "lanes.two_chains", "i3 + 1#u32", "i3 + 0#u32"),
    ("lanes: every claim leads to the first one's root", "Lanes.Verify", "lanes.roots_loop",
     "lanes.lane kernelsLaneInst v k", "lanes.lane kernelsLaneInst v 0#usize"),
    ("lanes: two claims on the kernel for one", "Lanes.Verify", "lanes.verify", "count = 1#usize",
     "count <= 2#usize"),
    ("lanes: longer public keys", "Lanes.Verify.Claim", "lanes.Claim.new", "i != i1", "i < i1"),
    ("signer: the cache of a later block serves an earlier one", "Signer.Signature", "signer.Signer.fill",
     "«at» = first", "«at» >= first"),
    ("signer: a leaf index can sign again", "Signer.Sign", "signer.Signer.sign", "next := i4", "next := i3"),
    ("signer: signing again frees the leaf indices above", "Signer.Sign", "signer.Signer.sign_again_at_used_leaf",
     "i2 >= self.next", "i2 != self.next"),
    ("signer: a path has the node, not its sibling", "Signer.Path", "signer.write_path_loop0",
     "i3 ^^^ 1#u32", "i3 ^^^ 0#u32"),
    ("signer: a resumed key makes the first nodes again", "Signer.Keygen", "signer.Keygen.advance",
     "UScalar.cast .U32 i)", "UScalar.cast .U32 0#usize)"),
    ("signer: a key that is not the registered one signs", "Signer.Registered", "signer.Keygen.registered",
     "else ok (none, self1)", "else ok (some signer, self1)"),
    ("signer: an unfinished key", "Signer.Keygen", "signer.Keygen.signer", "i > 0#usize", "i > 1#usize"),
    ("signer: a batch keeps the verdicts of the lanes that it does not use", "Signer.Verify",
     "signer.verify_batch_loop", "append out a i4", "append out a width"),
    ("vrf: another domain for the leaves", "Vrf.Words", "vrf_lanes.leaves", "76#u8, 69#u8, 65#u8, 70#u8",
     "76#u8, 69#u8, 65#u8, 75#u8"),
    ("vrf: a node hashes its left child twice", "Vrf.Words", "vrf_lanes.nodes", "Array.index_usize right 4#usize",
     "Array.index_usize left 4#usize"),
    ("vrf: the secrets are padded as SHA3", "Vrf.Secrets", "vrf_lanes.secrets", "vrf_lanes.FIRST <<<", "6#u64 <<<"),
    ("vrf: the leaves of a root have the slots of the first batch", "Vrf.Stack", "vrf_lanes.roots_loop0",
     "kernelsLaneInst secret t1", "kernelsLaneInst secret t"),
    ("vrf: another slot's secret", "Vrf.Roots", "vrf_lanes.leaf_run", "skip + wanted", "0#usize + wanted"),
    ("vrf: a pair hashes one child twice", "Vrf.Pairs", "vrf_lanes.pairs_loop", "i + 1#usize", "i + 0#usize"),
    ("vrf: a proof is climbed on the wrong side", "Vrf.Climb", "vrf_lanes.climb_loop0", "i3 = 0#u64", "i3 = 1#u64"),
    ("vrf: 31 levels", "Vrf.Climb", "vrf_lanes.verify_loop1", "32#usize", "31#usize"),
    ("vrf: the verifier leaves out a word of the root", "Vrf.Verify", "vrf_lanes.verify_loop2",
     "ok (i9 = i10)", "ok true"),
    ("vrf: longer proofs", "Vrf.Verify", "vrf_lanes.Claim.new", "i1 != i2", "i1 < i2"),
    ("vrf: the slot after the last is in the range", "Vrf.Nodes", "vrf.Tree.outside", "index > i1", "index > i"),
    ("vrf: a surrogate has another height", "Vrf.Nodes", "vrf.Tree.surrogate", "UScalar.cast .U8 z",
     "UScalar.cast .U8 0#u32"),
    ("vrf: a batch at an end of the range is whole", "Vrf.Nodes", "vrf.Tree.inside", "i >= i1", "i >= 0#u64"),
    ("vrf: a resumed key makes the first nodes again", "Vrf.Keygen", "vrf.Keygen.advance",
     "UScalar.cast .U64 i2", "UScalar.cast .U64 0#usize"),
    ("vrf: the nodes of another key are accepted", "Vrf.Keygen", "vrf.Keygen.start", "if b1", "if true"),
    ("vrf: an unfinished key", "Vrf.Key", "vrf.Keygen.key", "i > 0#usize", "i > 1#usize"),
    ("vrf: the nodes at hand serve every slot", "Vrf.Key", "vrf.Key.fill", "self.near_at != «at»", "false"),
    ("vrf: a proof has the node, not its sibling", "Vrf.Key", "vrf.Key.proof_loop", "i1 ^^^ 1#u64", "i1 ^^^ 0#u64"),
    ("vrf: a proof for the slot after the last", "Vrf.Key", "vrf.Key.prove", "slot > self.tree.last",
     "slot < self.tree.last"),
    ("vrf: a cache of another root", "Vrf.Cache", "vrf.Key.read", "if b\n", "if true\n"),
    ("vrf: a cache whose first proof is not checked", "Vrf.Cache", "vrf.Key.read", "if b2\n", "if true\n"),
    ("vrf: a cache whose last proof is not checked", "Vrf.Cache", "vrf.Key.read", "if b3\n", "if true\n"),
    ("vrf: a batch forgets its last claim", "Vrf.Public", "vrf.verify_batch_loop0", "ok (Slice.len claims)", "ok i"),
]
# The same, in the model of the x86-64 build: only what differs from the one for Arm.
PROOF_X86_64 = [
    ("avx2: a rotation loses its lowest bit", "Lanes.Avx",
     "core.core_arch.x86.__m256i.Insts.LibxmssKernelsLane.xor_rotated", "63#i32", "62#i32"),
    ("avx2: χ negates the other lane", "Lanes.Avx",
     "core.core_arch.x86.__m256i.Insts.LibxmssKernelsLane.chi", "andnot_si256 b c", "andnot_si256 c b"),
    ("avx512: another truth table for χ", "Lanes.Avx",
     "core.core_arch.x86.__m512i.Insts.LibxmssKernelsLane.chi", "210#i32", "180#i32"),
    ("avx512: the upper states read the lower ones", "Lanes.Avx",
     "core.core_arch.x86.__m512i.Insts.LibxmssKernelsLane.get", "k < 4#usize", "k < 5#usize"),
]
# (what, definition, text, replacement), in the model of an instruction. The ones of INTEL must also
# make the proof about its kernels fail, which any computer can check.
ARM = [
    ("bcax: the other operand is negated", "core.core_arch.aarch64.neon.generated.vbcaxq_u64",
     "(b.lane0 &&& ~~~c.lane0)", "(c.lane0 &&& ~~~b.lane0)"),
    ("eor3: the upper lane has two operands", "core.core_arch.aarch64.neon.generated.veor3q_u64", " ^^^ c.lane1", ""),
    ("rax1: the upper lane is not rotated", "core.core_arch.aarch64.neon.generated.vrax1q_u64",
     "b.lane1 1#u32", "b.lane1 0#u32"),
    ("xar: the rotation is to the left", "core.core_arch.aarch64.neon.generated.vxarq_u64",
     "b.lane0).bv.rotateRight", "b.lane0).bv.rotateLeft"),
    ("eor: the upper lane is the lower one", "core.core_arch.arm_shared.neon.generated.veorq_u64",
     "b.lane1", "b.lane0"),
    ("combine: the halves are swapped", "core.core_arch.arm_shared.neon.generated.vcombine_u64",
     "⟨low.lane0, high.lane0⟩", "⟨high.lane0, low.lane0⟩"),
    ("dup: the upper lane is zero", "core.core_arch.arm_shared.neon.generated.vdupq_n_u64", "⟨a, a⟩", "⟨a, 0#u64⟩"),
    ("get: always the lower lane", "core.core_arch.arm_shared.neon.generated.vgetq_lane_u64",
     "else a.lane1", "else a.lane0"),
    ("ushl: the count is the whole lane, not its last byte", "ushl", "n.bv.setWidth 8", "n.bv"),
    ("ushl: a negative count does not shift", "ushl", "x.bv >>> (-s).toNat", "x.bv"),
]
INTEL = [
    ("andnot: the other operand is negated", "core.core_arch.x86.avx2._mm256_andnot_si256",
     "(toLanes64 a.lane) (toLanes64 b.lane)", "(toLanes64 b.lane) (toLanes64 a.lane)"),
    ("set: the lanes are in the order of the arguments", "core.core_arch.x86.avx._mm256_set_epi64x",
     "fun d c b a", "fun a b c d"),
    ("extract: always the first lane", "core.core_arch.x86_64.avx._mm256_extract_epi64",
     "Fin.ofNat 4 INDEX.val.toNat", "0"),
    ("extracti64x4: always the lower half", "core.core_arch.x86.avx512f._mm512_extracti64x4_epi64",
     "4 * (Lanes64.imm8 IMM1.bv % 2)", "0"),
    ("ternary: the first two operands are swapped", "core.core_arch.x86.avx512f._mm512_ternarylogic_epi64",
     "(toLanes64 a.lane) (toLanes64 b.lane)", "(toLanes64 b.lane) (toLanes64 a.lane)"),
]


KERNELS = {"neon.rs": {"arm64"}, "avx2.rs": {"avx2"}, "avx512.rs": {"avx512f"}}

# (what, file, text, replacement)
KRAKEN = [
    ("vpaddq subtracts", LANES, "a k + b k", "a k - b k"),
    ("vpxor is an or", LANES, "a k ^^^ b k", "a k ||| b k"),
    ("vpor is an xor", LANES, "fun k ↦ a k ||| b k", "fun k ↦ a k ^^^ b k"),
    ("vpandn negates the second operand", LANES, "~~~a k &&& b k", "a k &&& ~~~b k"),
    ("vpsllq takes its count modulo 64", LANES, "if count < 64 then a k <<< count else 0#64",
     "a k <<< (count % 64)"),
    ("vpsrlq takes its count modulo 64", LANES, "if count < 64 then a k >>> count else 0#64",
     "a k >>> (count % 64)"),
    ("vpsllq reads the high lane of the count", LANES, "sll a (count 0)", "sll a (count 1)"),
    ("vpsrlq reads the low 32 bits of the count", LANES, "srl a (count 0).toNat",
     "srl a ((count 0).setWidth 32).toNat"),
    ("vprorq rotates left", LANES, "rotateRight", "rotateLeft"),
    ("vpternlogq takes its operands in the other order", LANES,
     "4 * ((a k).getLsbD i).toNat + 2 * ((b k).getLsbD i).toNat + ((c k).getLsbD i).toNat",
     "4 * ((c k).getLsbD i).toNat + 2 * ((b k).getLsbD i).toNat + ((a k).getLsbD i).toNat"),
    ("an immediate has 7 bits", LANES, "i.setWidth 8", "i.setWidth 7"),
    ("vmovd extends the sign", LANES, "x.setWidth 64", "x.signExtend 64"),
]


def needed(what, path, definition):
    """What the CPU must have one of for this bug to run, if anything."""
    if definition == "ternary" or "._mm512" in definition:
        return {"avx512f"}
    if "in registers" in what:  # only the kernels with `HOLDS_A_STATE` run this code
        return {"arm64", "avx512f"}
    return KERNELS.get(pathlib.Path(path).name)


def cpu():
    """What this CPU has, by the names that `needed` gives."""
    try:
        flags = pathlib.Path("/proc/cpuinfo").read_text(encoding="utf-8").split()
    except FileNotFoundError:
        flags = []
    return {platform.machine().replace("aarch64", "arm64"), *flags}


def replace(source, old, new, definition=""):
    """`source` with the bug, or None if the text is not there exactly once."""
    start, end = 0, len(source)
    if definition:
        found = re.search(rf"\bdef\s+{re.escape(definition)}\s.*?(?=\n/--|\n@\[|\Z)", source, re.S)
        if not found:
            return None
        start, end = found.span()
    if source.count(old, start, end) != 1:
        return None
    at = source.index(old, start)
    return source[:at] + new + source[at + len(old):]


def run(command, cwd, **env):
    done = subprocess.Popen(command, cwd=cwd, env=os.environ | env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
    try:
        out, _ = done.communicate(timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        os.killpg(done.pid, signal.SIGKILL)
        out, _ = done.communicate()
        return True, f"{out}\nstill running after {TIMEOUT} s"  # a check must fail, not hang
    return done.returncode == 0, out


# Each check gives (the bug could be tried, it passes, output).
def rust(copy):
    # Without the release build's slow optimizations. Every bug compiles the crate again.
    env = {"CARGO_TARGET_DIR": "target", "CARGO_PROFILE_RELEASE_LTO": "off",
           "CARGO_PROFILE_RELEASE_CODEGEN_UNITS": "16"}
    built, out = run(["cargo", "test", "--release", "--no-run"], copy, **env)
    if not built:
        return False, False, out
    return True, *run(["cargo", "test", "--release"], copy, **env)


def proofs(project, code, modules):
    def check(copy):
        if project != LEAN:
            subprocess.run(["./scripts/assemble_x86_64.sh"], cwd=copy / "verification", check=True)
        built, out = run(["lake", "build", code], copy / project)
        if not built:
            return False, False, out
        return True, *run(["lake", "build", *modules], copy / project)
    return check


def partial(machine, has):
    """`--partial` on an x86-64 CPU without AVX-512: the bugs in those instructions are not tried either."""
    return "--partial" if machine == "x86_64" and "avx512f" not in has else ""


def instructions(copy):
    passes, out = run(["make", "instructions"], copy / "verification", PARTIAL=partial(platform.machine(), cpu()))
    return passes or "the model differs from the CPU" in out, passes, out


def kraken(copy):
    built, out = run(["lake", "build", "Lanes64"], copy / CROSSCHECK)
    if not built:
        return False, False, out
    return True, *run(["lake", "build"], copy / CROSSCHECK)


def groups():
    """For each name, the lists of (what, file, definition, text, replacement, check), after a check
    of the same kind that must pass."""
    def modules(bugs):
        return sorted({f"Libxmss.Proofs.{module}" for _, module, *_ in bugs})

    def proof(project, folder, bugs):
        code = "Libxmss.Code.Funs"
        return proofs(project, code, modules(bugs)), [
            (what, f"{folder}/{FUNS}", where, old, new, proofs(project, code, [f"Libxmss.Proofs.{module}"]))
            for what, module, where, old, new in bugs]

    x86_64_proof, bugs = proof("verification/.x86_64", X86_64, PROOF_X86_64)
    kernels = proofs("verification/.x86_64", "Libxmss.Code.Funs", ["Libxmss.Proofs.Lanes.Avx"])
    bugs += [(what, f"{X86_64}/{INSTRUCTIONS}", where, old, new, kernels) for what, where, old, new in INTEL]
    x86_64 = platform.machine() == "x86_64"
    return {
        "rust": [(rust, [(what, file, "", old, new, rust) for what, file, old, new in RUST])],
        "proof": [proof(LEAN, LEAN, PROOF), (x86_64_proof, bugs)],
        "instructions": [(instructions, [
            (what, f"{X86_64 if x86_64 else LEAN}/{INSTRUCTIONS}", where, old, new, instructions)
            for what, where, old, new in (INTEL if x86_64 else ARM)])],
        "kraken": [(kraken, [(what, file, "", old, new, kraken) for what, file, old, new in KRAKEN])],
    }


def copy_checkout(copy):
    files = subprocess.run(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
                           cwd=ROOT, check=True, capture_output=True, text=True).stdout
    for name in filter(None, files.split("\0")):
        if (ROOT / name).is_file():
            (copy / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / name, copy / name)
    # The compiled dependencies are only read, our own modules are built again.
    for project in LEAN, "verification/.x86_64", CROSSCHECK:
        lake = ROOT / project / ".lake"
        if (lake / "packages").exists():
            (copy / project / ".lake").mkdir(parents=True)
            (copy / project / ".lake/packages").symlink_to((lake / "packages").resolve())
        if (lake / "build").exists():
            shutil.copytree(lake / "build", copy / project / ".lake/build")


def main(names, part=0, parts=1):
    """All bugs, or only the ones at `part`, `part + parts`..."""
    missed = 0
    with tempfile.TemporaryDirectory() as folder:
        copy = pathlib.Path(folder)
        copy_checkout(copy)
        for name in names or groups():
            for check, bugs in groups()[name]:
                if not (bugs := bugs[part::parts]):
                    continue
                tried, passes, out = check(copy)
                if not (tried and passes):
                    sys.exit(f"{out[-4000:]}\n{name}: the check does not pass without any bug")
                for what, path, where, old, new, check in bugs:
                    needs = needed(what, path, where) if name != "proof" else None  # a proof runs nothing
                    if needs and not needs & cpu():
                        print(f"{name}: not tried, as this CPU has no {' or '.join(sorted(needs))}: {what}", flush=True)
                        continue
                    source = (copy / path).read_text(encoding="utf-8")
                    planted = replace(source, old, new, where)
                    if planted is None:
                        sys.exit(f"{path} does not have {old!r} once: update this script")
                    (copy / path).write_text(planted, encoding="utf-8")
                    tried, passes, out = check(copy)
                    (copy / path).write_text(source, encoding="utf-8")
                    if not tried:
                        sys.exit(f"{out[-4000:]}\n{name}: this bug does not compile: {what}")
                    missed += passes
                    result = "caught" if not passes else "MISSED, still running" if "still running" in out else "MISSED"
                    print(f"{name}: {result}: {what}", flush=True)
    if missed:
        sys.exit(f"{missed} planted bugs were missed")


if __name__ == "__main__":
    names = sys.argv[1:]
    part, parts = 1, 1
    if names and names[-1].startswith("--part="):  # --part=2/4: the second quarter
        part, parts = map(int, names.pop().removeprefix("--part=").split("/"))
        if not 1 <= part <= parts:
            sys.exit("--part=I/N needs 1 <= I <= N")
    main(names, part - 1, parts)
