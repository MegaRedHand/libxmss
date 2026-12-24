"""Plants bugs in the Rust and in its Lean model, one at a time, and fails if the check that should
notice one does not.

Usage: python3 -I scripts/planted_bugs.py [rust] [proof] [kraken]     (from verification/; all by default)

* `rust`: a bug in crates/xmss/src must make the tests of the crate fail.
* `proof`: the same kind of bug in the Aeneas model must make the proofs fail. The ones in PENDING
  are in code with no theorem yet. The run fails once a proof catches one: move it to PROOF.
* `kraken`: a bug in our models of the x86-64 vector instructions must make `make kraken-crosscheck` fail.

Each check must also pass without any bug, or its failures would mean nothing. Works on a copy of
the checkout, uncommitted changes included, in a temporary directory.
"""
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
SRC = "crates/xmss/src"
LEAN = "verification/lean"
FUNS = f"{LEAN}/Libxmss/Code/Funs.lean"
CROSSCHECK = "verification/kraken-crosscheck"
LANES = "verification/x86_64/Libxmss/Code/Lanes64.lean"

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
]
PROOF = [
    ("keccak: ρ rotates a lane by 45, not 44", FUNS, "rotate_left i45 44#u32", "rotate_left i45 45#u32"),
    ("keccak: a bit of the last round constant", FUNS, "9223372039002292232#u64", "9223372039002292233#u64"),
    ("keccak: 23 rounds", FUNS, "if i < 24#usize", "if i < 23#usize"),
]
PENDING = [
    ("sponge: Keccak-256 pads as SHA3-256", FUNS, "Sponge.pad self 1#u8", "Sponge.pad self 6#u8"),
    ("sponge: SHAKE256 pads as Keccak-256", FUNS, "Sponge.pad self 31#u8", "Sponge.pad self 1#u8"),
    ("hash: the last two words of an address are swapped", FUNS,
     "i3, i4, i5, i6, i7, i8, i9, i10, i11", "i3, i8, i9, i10, i11, i4, i5, i6, i7"),
    ("wots: the digits of a byte are reversed", FUNS, "i2 >>> i6", "i2 >>> i5"),
    ("wots: the chains of a leaf are one step short", FUNS, "wots.chain p e i a 0#u8 i2\n    let i3 ← i1 + hash.N\n"
     "    let (s1, index_mut_back) ←\n      core.array.Array.index_mut (core.ops.index.IndexMutSlice\n"
     "        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) values\n        { start := i1, «end» := i3 }\n"
     "    let s2 ← lift (Array.to_slice «end»)",
     "wots.chain p e i a 1#u8 i2\n    let i3 ← i1 + hash.N\n"
     "    let (s1, index_mut_back) ←\n      core.array.Array.index_mut (core.ops.index.IndexMutSlice\n"
     "        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) values\n        { start := i1, «end» := i3 }\n"
     "    let s2 ← lift (Array.to_slice «end»)"),
    ("wots: another target sum", FUNS, "TARGET_SUM : Std.U32 := 160#u32", "TARGET_SUM : Std.U32 := 161#u32"),
    ("wots: the increment drops the carry", FUNS, "wots.increment_loop a i1", "ok a"),
    ("wots: the search stops after 2^31 attempts", FUNS, "1#u64 <<< 32#i32", "1#u64 <<< 31#i32"),
    ("tree: the children are swapped", FUNS, "if i2 = 0#u32", "if i2 = 1#u32"),
    ("tree: the surrogate is of node 0", FUNS, "hash.SURROGATE 0#u32 z 1#u32", "hash.SURROGATE 0#u32 z 0#u32"),
    # Not in RUST: the test of the bound would hash 2^33 one-time keys before it fails.
    ("scheme: keys over 2^33 leaf indices", FUNS, "if b > tree.HEIGHT", "if b > 33#u32"),
    ("scheme: one leaf index too many", FUNS, "if i >= i1", "if i > i1"),
    ("scheme: longer public keys", FUNS, "if i != i1", "if i < i1"),
    ("scheme: shorter messages", FUNS, "if i2 != hash.MESSAGE_LEN", "if i2 > hash.MESSAGE_LEN"),
]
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


def run(command, cwd, **env):
    done = subprocess.run(command, cwd=cwd, env=os.environ | env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode == 0, done.stdout


# Each check gives (the bug could be tried, it passes, output).
def rust(copy):
    built, out = run(["cargo", "test", "--release", "--no-run"], copy, CARGO_TARGET_DIR="target")
    if not built:
        return False, False, out
    return True, *run(["cargo", "test", "--release"], copy, CARGO_TARGET_DIR="target")


def proof(copy):
    built, out = run(["lake", "build", "Libxmss.Code.Funs"], copy / LEAN)
    if not built:
        return False, False, out
    return True, *run(["lake", "build"], copy / LEAN)


def kraken(copy):
    built, out = run(["lake", "build", "Lanes64"], copy / CROSSCHECK)
    if not built:
        return False, False, out
    return True, *run(["lake", "build"], copy / CROSSCHECK)


def copy_checkout(copy):
    files = subprocess.run(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
                           cwd=ROOT, check=True, capture_output=True, text=True).stdout
    for name in filter(None, files.split("\0")):
        if (ROOT / name).is_file():
            (copy / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / name, copy / name)
    # The compiled dependencies are only read, our own modules are built again.
    for project in LEAN, CROSSCHECK:
        lake = ROOT / project / ".lake"
        if lake.exists():
            (copy / project / ".lake").mkdir()
            (copy / project / ".lake/packages").symlink_to((lake / "packages").resolve())
            if (lake / "build").exists():
                shutil.copytree(lake / "build", copy / project / ".lake/build")


CHECKS = {"rust": (rust, RUST, []), "proof": (proof, PROOF, PENDING),
          "kraken": (kraken, KRAKEN, [])}


def main(names):
    failures = 0
    with tempfile.TemporaryDirectory() as folder:
        copy = pathlib.Path(folder)
        copy_checkout(copy)
        for name in names or CHECKS:
            check, bugs, pending = CHECKS[name]
            tried, passes, out = check(copy)
            if not (tried and passes):
                sys.exit(f"{out[-4000:]}\n{name}: the check does not pass without any bug")
            for bug in bugs + pending:
                what, path, old, new = bug
                source = (copy / path).read_text(encoding="utf-8")
                if source.count(old) != 1:
                    sys.exit(f"{path} has {old!r} {source.count(old)} times: update this script")
                (copy / path).write_text(source.replace(old, new), encoding="utf-8")
                tried, passes, out = check(copy)
                (copy / path).write_text(source, encoding="utf-8")
                if not tried:
                    sys.exit(f"{out[-4000:]}\n{name}: this bug does not compile: {what}")
                if bug in pending:
                    failures += not passes
                    result = "pending" if passes else "CAUGHT, so no longer pending"
                else:
                    failures += passes
                    result = "MISSED" if passes else "caught"
                print(f"{name}: {result}: {what}", flush=True)
    if failures:
        sys.exit(f"{failures} planted bugs did not end as expected")


if __name__ == "__main__":
    main(sys.argv[1:])
