"""Send signatures of the §9 root to the Lean chain transport. Uses public test material.

    make -C security crypto                      # once: builds the Lean driver
    python3 security/model/compact_example.py
"""
from chain import cut
from cylor import Signer, U32
from test_compact import Lean


def main():
    signer = Signer(bytes(range(64)), 0x22)        # public seed, three layers of 2,048
    first, second = signer.sign(b"example", U32(0)), signer.sign(b"example", U32(1))
    lean = Lean()
    lean.root("chain", signer.PK)                  # the chain pins the key, no certificate yet
    for message, signature, left_out in [(U32(0), first, 2), (U32(0), first, 0), (U32(1), second, 2)]:
        payload = cut(signer.PK, signature, left_out)
        address, _, _, rebuilt = lean.step("chain", b"example", message, payload)
        verdict = f"valid at {address}, rebuilt the detached signature" if address else "invalid"
        assert rebuilt in (None, signature)
        print(f"{len(payload):>6} bytes sent: {verdict}")
    lean.close()


if __name__ == "__main__":
    main()
