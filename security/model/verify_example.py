"""Sign the §9 vector in Python, verify the bytes in Lean. Uses public test material.

    make -C security crypto                      # once: builds the Lean driver
    python3 security/model/verify_example.py
"""
import subprocess

from cylor import Signer, U32
from test_verify import EXE


def main():
    signer = Signer(bytes(range(64)), 0x22)        # public seed, three layers of 2,048
    signature = signer.sign(b"example", U32(0))    # 28,137 bytes at address (0,0,0)
    for context in (b"example", b"another"):
        fields = (signer.PK, context, U32(0), signature)
        data = b"".join(b"%d\n" % len(x) + x for x in fields)
        answer = subprocess.run([EXE, "1"], input=data, capture_output=True, check=True)
        print(answer.stdout.decode(), end="")


if __name__ == "__main__":
    main()
