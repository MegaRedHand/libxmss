"""Compares libxmss with the specification's Python signer:
`cargo run --release -- --dump 3 | python3 python.py ../../verification/lean/.lake/packages/leanxmss/evm`.
Each case takes the Python signer several seconds."""

import sys

sys.path.insert(0, sys.argv[1])
import xmss

count = 0
for line in sys.stdin:
    seed, b, e, m, public, signature = line.split()
    seed, m, public, signature = map(bytes.fromhex, (seed, m, public, signature))
    pk, sk = xmss.keygen_range(seed, 0, 2 ** int(b) - 1)
    assert pk == public, f"public key, case {count}"
    assert xmss.sign(sk, int(e), m) == signature, f"signature, case {count}"
    assert xmss.verify(pk, m, signature), f"verdict, case {count}"
    count += 1
print(f"{count} keys and signatures: all equal")
