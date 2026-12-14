# Cylor XMSS

Cylor signs documents under one public key and can link them into a
history. This repository contains the [signature specification](docs/cylor-xmss-spec.md),
[illustrated guide](docs/cylor-xmss-guide.html), [two-document example](docs/cylor-xmss-two-documents.pdf),
Lean proofs, executable models and measurements.

**Research only.** Independent cryptographic review is pending. Start
with the [assumptions and limits](security/ASSURANCE.md) before evaluating
the construction. Use synthetic documents and disposable keys.

## Run the reference

The [Lean reference](security/REFERENCE.md) signs and verifies
[v3 documents](docs/cylor-xmss-spec.md) and publishes, reads and compares
[revision 2 histories](docs/cylor-xmss-history.md). It uses a local Linux
research store. **Use disposable test seeds only.** Restoring a snapshot
can reuse signing positions or roll back reader checkpoints.

With the [build dependencies](security/REFERENCE.md#build-and-run) installed,
run these commands from the checkout.

```sh
make -C security demo          # a process interruption, exact retry and two readers
make -C security conformance   # proofs, Lean/Python comparisons, public vectors and recovery
```

The [Python v1 client](security/CLIENT.md) signs through the PostgreSQL 17
service and verifies offline. Run its example and tests with
`make -C security client`.

With Rust 1.98 or later, `make -C security symbolic` checks
[what an observer can reconstruct](security/symbolic/README.md) from
v3 disclosures and revision 2 history bridges.

See [what the reference establishes](security/ASSURANCE.md), including
the [PostgreSQL service](security/POSTGRES.md) and its recovery assumptions.
See also the [v3 sizing calculator](security/SIZING.md),
[profile recommendations](security/DEFAULTS.md),
the [command examples and measurements](security/REFERENCE.md),
[proofs and assumptions](security/README.md) and
[backend contract](security/BACKEND.md).

## Reproduce the research

The [benchmark notes](security/baselines/README.md) explain the source
snapshots, historical revision identifiers and sanitized machine data.
The [website](site/index.html) can be built locally with Pandoc 3, Git
and Python 3 using `sh site/build.sh`. Open `_site/index.html` to view it.

See [contributing](CONTRIBUTING.md) and [reporting security concerns](SECURITY.md).

## License

Copyright 2026 Pouriya Zarbafian. Licensed under the [Apache License, Version 2.0](LICENSE).
