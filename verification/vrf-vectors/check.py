#!/usr/bin/env python3
"""Checks vectors of leanVRF with the Python of consensus-specs, which is the official specification.

    python3 -I check.py VECTORS [FOLDER]

It runs the functions of `specs/izar`, as written there, on a pinned commit. FOLDER holds
`beacon-chain.md` and `validator.md`; without it, they are downloaded.

The official specification has no pruned trees, where a hash stands for each node above no slot of the
key's range. That rule is leanVM's, and `pruned` below is ours. The rest runs as written: the secrets, the
leaves, the nodes, the root, the proofs and their verification.
"""

import hashlib
import pathlib
import re
import sys
import types
import urllib.request

COMMIT = "94a7e43fbd82cce6d3b694c84738874c60f708e1"
SHA256 = {
    "beacon-chain.md": "5916afd07f60faa04d4d403e7e0be6061a9d1fc6a98f2876bf5933d4081fa206",
    "validator.md": "e81f09ff6eea87308ea55507de11f6210a4d6797a60b0ac1fea4d5b1ab38f365",
}
FUNCTIONS = {
    "beacon-chain.md": ["shake256", "compute_vrf_leaf", "is_valid_vrf_proof"],
    "validator.md": ["compute_vrf_secret", "compute_vrf_node", "compute_vrf_root", "compute_vrf_proof"],
}
# What the vectors hold. A line lost, or not understood, must not go unnoticed.
LINES = {"key": 13, "proof": 37, "verify": 99}


class Uint64(int):
    def __new__(cls, value):
        assert 0 <= value < 2**64
        return super().__new__(cls, value)


def fixed(length):
    def make(data):
        assert len(data) == length
        return bytes(data)

    return make


def specification(folder):
    names = {
        "Uint64": Uint64,
        "Slot": Uint64,
        "ValidatorIndex": int,
        "BeaconState": None,
        "Bytes32": fixed(32),
        "Bytes40": fixed(40),
        "VRFProof": lambda data: data,
        "VRFRoot": fixed(40),
        "shake256_hash": hashlib.shake_256,
        "uint_to_bytes": lambda x: int(x).to_bytes(8, "little"),
    }
    for file, functions in FUNCTIONS.items():
        if folder:
            text = (folder / file).read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/ethereum/consensus-specs/{COMMIT}/specs/izar/{file}"
            text = urllib.request.urlopen(url, timeout=60).read()
        assert hashlib.sha256(text).hexdigest() == SHA256[file], f"{file} is not the pinned one"
        text = text.decode()
        for name, value in re.findall(r"^\| `(VRF_\w+)`\s*\| `(.*?)`", text, re.M):
            names[name] = eval(value, dict(names))
        for name in functions:
            (code,) = re.findall(rf"^```python\n(def {name}\(.*?)^```", text, re.M | re.S)
            exec(code, names)
    return names


def pruned(spec, seed, first, last):
    """The specification with the tree of `seed` over the slots `first..=last`."""
    names = dict(spec)
    known = {}

    def node(vrf_seed, height, index):
        assert vrf_seed == seed
        if (height, index) not in known:
            if index << height > last or ((index + 1) << height) - 1 < first:
                data = b"VRF_SURROGATE" + seed + index.to_bytes(8, "little") + bytes([height])
                known[height, index] = hashlib.shake_256(data).digest(40)
            else:
                known[height, index] = official(vrf_seed, Uint64(height), Uint64(index))
        return known[height, index]

    # The official functions call each other by these names, so `node` is called for each node.
    for file, functions in FUNCTIONS.items():
        for name in functions:
            names[name] = types.FunctionType(spec[name].__code__, names, name)
    official = names["compute_vrf_node"]
    names["compute_vrf_node"] = node
    return names


def check_key(spec, seed, first, last, root, cache):
    assert spec["compute_vrf_root"](seed) == root
    assert cache[:8] == first.to_bytes(4, "little") + last.to_bytes(4, "little")
    height = ((last - first).bit_length() + 1) // 2
    indices = range(first >> height, (last >> height) + 1)
    assert cache[8:] == b"".join(spec["compute_vrf_node"](seed, height, i) for i in indices)


def main():
    spec = specification(pathlib.Path(sys.argv[2]) if len(sys.argv) > 2 else None)
    trees = {}
    count = dict.fromkeys(LINES, 0)
    for line in pathlib.Path(sys.argv[1]).read_text().splitlines():
        kind, *fields = line.split()
        count[kind] += 1
        if kind == "verify":
            root, slot, proof = bytes.fromhex(fields[0]), int(fields[1]), bytes.fromhex(fields[2])
            assert len(proof) == 40 * (spec["VRF_TREE_DEPTH"] + 1)
            state = types.SimpleNamespace(validators=[types.SimpleNamespace(vrf_root=root)])
            parts = [proof[i : i + 40] for i in range(0, len(proof), 40)]
            valid = spec["is_valid_vrf_proof"](state, 0, Uint64(slot), parts)
            assert str(valid).lower() == fields[3], line
            continue
        seed, first, last = bytes.fromhex(fields[0]), int(fields[1]), int(fields[2])
        tree = trees.setdefault((seed, first, last), pruned(spec, seed, first, last))
        if kind == "key":
            check_key(tree, seed, first, last, bytes.fromhex(fields[3]), bytes.fromhex(fields[4]))
        else:
            proof = tree["compute_vrf_proof"](seed, Uint64(int(fields[3])))
            assert b"".join(proof) == bytes.fromhex(fields[4]), line
    assert count == LINES, count
    print("the official specification agrees:", count)


if __name__ == "__main__":
    main()
