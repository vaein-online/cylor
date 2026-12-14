# Contributing to Cylor

Use a public issue to discuss changes to the wire format, proof assumptions
or intended workload before starting a large change. For sensitive reports,
follow [the private reporting guidance](SECURITY.md).

1. Create a branch from `main`. Use synthetic documents and disposable keys.
2. Add a focused regression test. For a protocol change, describe the effect
   on existing signatures, history readers and published test vectors.
3. Follow [the build guide](security/REFERENCE.md#build-and-run). For reference
   changes, run `make -C security check`. The [service](security/POSTGRES.md)
   and [symbolic checks](security/symbolic/README.md) have separate dependencies.
   For the website, run `sh site/build.sh` using Pandoc 3 and Python 3.
4. In your pull request, explain the result and list the checks you ran.
   Distinguish proved properties, test observations and assumptions.
   Remove local paths, credentials and personal data from examples and logs.

Submit only material you have the right to contribute under the
[Apache License, Version 2.0](LICENSE).
