# Cylor XMSS

Cylor is an experimental signature scheme that combines XMSS with hash
chains. With one trusted public key, you can verify documents offline
in any order. The last document signed can be the first one you verify.

This repository includes a Lean reference implementation and proofs,
a Python model, and benchmarks.

[Two-document walkthrough (PDF)](docs/cylor-xmss-two-documents.pdf) ·
[Illustrated guide (HTML)](docs/cylor-xmss-guide.html) ·
[Signature specification (v3)](docs/cylor-xmss-spec.md) ·
[Signed histories (revision 2)](docs/cylor-xmss-history.md)

> **Research only.** Use synthetic documents and disposable keys. The
> signer must never reuse a signing position. Restoring an old snapshot
> can cause reuse or erase a reader’s progress. Independent cryptographic
> review is pending. See [what the proofs and tests establish](security/ASSURANCE.md).

## Verify two receipts in reverse order

Run this from the repository root on Linux with Python 3.10 or later.
The [Python model](security/model/cylor.py) uses only the standard library.
It creates a fresh key for this run and keeps the signing state in memory.

```sh
PYTHONPATH=security/model python3 -B -c '
from secrets import token_bytes
from cylor import Signer, verify

signer = Signer(token_bytes(64), 0x11)
context = b"receipts"
first = signer.sign(context, b"order 41")
second = signer.sign(context, b"order 42")

print(verify(signer.PK, context, b"order 42", second))
print(verify(signer.PK, context, b"order 41", first))
print(verify(signer.PK, context, b"order 43", first))
'
```

The first two checks return `(0, 1)` and `(0, 0)`, the signing positions of
the two receipts. The third returns `None` because the signature for
order 41 does not authenticate order 43.

## What the positions tell you

Cylor uses XMSS to sign each step from the root key down to the document.
At every level, the signature also reveals a value from a hash chain.
In the example, applying the [chain function](docs/cylor-xmss-spec.md#4-key-generation-and-disclosures)
once to the value at `(0, 1)` gives the value at `(0, 0)`. Anyone with
the two signatures can check that relationship.

The signer chooses the capacity up front. The example uses
[profile `0x11`](security/DEFAULTS.md), with 1,024 × 1,024 signing
positions, a 265-byte public key and 18,517 bytes per detached signature.
An interrupted signing attempt can consume a position, so a gap alone
does not tell you whether a document is missing.

## Check a signed history

The optional [history protocol](docs/cylor-xmss-history.md#what-a-reader-learns)
links each document to the earlier records in its application. A reader
can check continuity across a gap and keep track of which signatures
remain unchecked.

To see this in the Lean reference implementation, install the
[build dependencies](security/REFERENCE.md#build-and-run) on x86-64 Linux
and run the demo from the repository root.

```sh
make -C security demo
```

The demo interrupts the signer, restarts it and publishes three records.
One reader checks all three signatures. The other uses the middle
record’s position and digest to connect the first and last. Both reach
the same history commitment, but only the first reports `complete True`.

## Explore the research

| Goal | Where to start |
| --- | --- |
| Check the proofs and compare Lean with Python | [Conformance checks](security/REFERENCE.md#conformance-from-a-clean-checkout) · `make -C security conformance` |
| Examine the security assumptions | [Proofs and bounds](security/README.md) · [What a reader can reconstruct](security/symbolic/README.md) · `make -C security symbolic` (Rust 1.98+) |
| Estimate capacity and cost | [Sizing calculator](security/SIZING.md) · [Reference benchmarks](security/BENCHMARK.md) · [Service benchmarks](security/POSTGRES-BENCHMARK.md) |
| Use Rust from a separate project | [Rust v1 example and recovery](security/client/rust-example/README.md) · `make -C security rust-client` |
| Try the signing service | [Python v1 client](security/CLIENT.md) · [PostgreSQL 17 service](security/POSTGRES.md) · `make -C security client` |
| Study crash recovery | [Storage contract](security/BACKEND.md) · [Local store](security/LOCAL.md) · [Recovery experiments](security/RECOVERY.md) |

The [benchmark notes](security/baselines/README.md) explain how to
check the recorded results and rerun comparisons with the archived
source and sanitized measurements.

## Build the website locally

With Git, Pandoc 3 and Python 3 installed, run `sh site/build.sh` from
the repository root and open `_site/index.html`.

## Contributing

See the [contribution guide](CONTRIBUTING.md) for development and testing.
Please [report security concerns privately](SECURITY.md).

## License

Copyright 2026 Pouriya Zarbafian. Licensed under the [Apache License, Version 2.0](LICENSE).
