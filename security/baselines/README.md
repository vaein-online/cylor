# Reproducing historical comparisons

The public history starts with a source snapshot. Revision identifiers
in the reports and measurement files identify the original experiments.
They need not resolve as Git commits in this repository. Timings describe
the recorded builds and hardware. A rebuild can give different results.

Use a clean Git clone for new measurements. A single public commit
suffices. Some drivers use Git to record the revision or extract the
current source, so a source download without `.git` cannot run
all benchmarks. You can still check the tables offline. Each archive rerun compares the selected
baseline with the current build. Only the recorded tables describe
the original sequence of revisions.

These source archives contain only the Lean packages under `lean/`.
The [archive driver](../model/bench_archives.py) unpacks the three
service baselines automatically. The [signer comparison](../SIGNER.md#compare-complete-slots-with-the-previous-signer)
and [XMSS comparison](../XMSS.md#reproduce-the-comparisons) show how to
use the other two inputs.

| Source | Role |
| --- | --- |
| [7b8fe7c](7b8fe7c.tar.gz) | Signer before disclosure checkpoints |
| [835951a](835951a.tar.gz) | Service before packed archives |
| [d3df04d](d3df04d.tar.gz) | Packed archive loader |
| [f946e2e](f946e2e.tar.gz) | Bounded archive loader |
| [reference_check-v3.c](reference_check-v3.c) | Original 64-byte reference harness |

Run `make -C security bench-postgres-check` to verify the recorded service
results without a database. Run `make -C security bench-check` for the
reference results. The public measurement files retain the filesystem type
and storage model. Device paths, mount options and account names are omitted.
