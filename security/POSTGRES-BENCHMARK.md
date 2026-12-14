# What the signing service costs on PostgreSQL 17

Measurements on one machine with disposable keys. They support resource
estimates and carry no security claim. The [service](POSTGRES.md) signs
through the same sockets and durable transactions it uses outside the
benchmark. A [separate paired experiment](#four-way-tree-builds-on-the-service)
measures how much of the startup and rollover delay four cores can save.

The comparisons below use the original three profiles. The
[service sizing runs](#service-sizing-runs) add the remaining three
defaults. Use the [calculator](SIZING.md#size-the-postgresql-service)
to compare all six against the same workload and caps.

A steady signature took **22 to 27 ms** at the median on this drive.
The test store took 15 to 19 ms. With longer histories, publication
and archive delivery on PostgreSQL avoided the test store's cost of
rewriting earlier records. Archive **memory** still grew with every
record. For an application that needs only the current head and coverage,
the compact reader kept the service close to its publishing footprint.
On `0x22` the publisher and compact reader each fit in 25 MiB of service
memory. In the original run, reopening 2,048 archived records took
30.9 seconds and raised the peak to 1.55 GiB. Use the
[latest archive comparison](#auditing-large-documents) for current reader costs.

**Rerunning archive comparisons.** Use a clean Git clone. Each archive
benchmark compares the selected [historical baseline](baselines/README.md)
with the service built from your current checkout. The recorded results
below describe successive changes. A fresh comparison against the current
service includes any later changes too. Keep new measurements separate
from the historical tables.

## From a fresh root to a steady signer

Each pair gives **service / Linux test store** in seconds, median elapsed
time. Both used ext4. The local figures use just the ext4 cases of the
[reference benchmark](BENCHMARK.md), including for `0x01`. The service runs
predate [stride-32 checkpoints](BENCHMARK.md#disclosure-checkpoints).
The local runs include them, so differences in signing time include
both the store and the change to the signer.

<!-- table setup -->
| Profile | Create | First | Next after restart | Restart through reply | Bottom rollover |
| --- | --- | --- | --- | --- | --- |
| 0x01 | 5.602 / 5.542 | 0.031 / 5.460 | 0.024 / 5.489 | 5.577 / 5.519 | exhausted |
| 0x11 | 5.552 / 5.590 | 5.584 / 11.035 | 5.482 / 5.521 | 10.987 / 5.547 | 5.534 / 5.525 |
| 0x22 | 11.000 / 11.187 | 22.124 / 32.961 | 10.891 / 10.989 | 22.047 / 11.010 | 10.995 / 11.018 |
<!-- end -->

All three keys contributed to each create and first-signature median
except for one uncertain first signature on `0x01`. Every measured
rollover is the median of three. On `0x22` the intervening block switches
at ordinals 1,024, 3,072 and 5,120 took a median 27.1 ms. Both trees of
the slot were already cached.

The [service builds and keeps the root slot](lean/postgres/CylorService.lean)
during both `create` and `serve`. The first request builds only the
remaining slots. On a one-level root it can sign immediately. On a
deeper root the first request after recovery still builds the bottom
slot. The reference starts signing with an empty cache in both cases.

Each profile has three fresh keys. On the first, we sign every position
through exhaustion (`0x01`) or through three bottom rollovers and another
16 signatures. On each of the other two, we stop the process after its
first signature, start a new one and sign at ordinal 1. PostgreSQL stays
up. **Next after restart** measures the signature alone. **Restart through
reply** adds the matched startup and recovery times on that key before
taking the median. The test store needs only `open` and the signature.
The service needs both `serve` and `recover` before that signature.

<!-- table restarts -->
| Profile | Serve (s) | Recover (ms) | Complete restarts |
| --- | --- | --- | --- |
| 0x01 | 5.528 | 24.7 | 2 |
| 0x11 | 5.472 | 34.0 | 2 |
| 0x22 | 11.133 | 22.4 | 2 |
<!-- end -->

Steady signing excludes the first signature, block switches and rollovers.
The two latency columns show median / p95 / p99 in milliseconds. The
remaining times are medians in milliseconds. Wall includes time waiting
for a processor. Wait share is the fraction of wall time lost to that
wait over all kept requests.

<!-- table steady -->
| Profile | Kept | Omitted | Service | Test store | Signer CPU | Backend CPU | Wall | Wait share |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0x01 | 672 | 351 | 22.3 / 36.7 / 50.5 | 15.0 / 31.2 / 40.9 | 5.59 | 0.63 | 27.1 | 18.2% |
| 0x11 | 2084 | 1001 | 22.2 / 30.3 / 43.6 | 16.9 / 35.2 / 45.1 | 6.81 | 0.70 | 25.8 | 20.6% |
| 0x22 | 4145 | 2009 | 26.8 / 36.2 / 54.5 | 18.9 / 30.9 / 44.1 | 9.86 | 0.78 | 31.2 | 17.4% |
<!-- end -->

## Four-way tree builds on the service

**Use [`cylorService --parallel`](POSTGRES.md#building-trees-in-parallel)
on hosts with four available cores and enough memory.** Serial builds
remain the default. These measurements used the same service loop and
PostgreSQL implementation in a test executable before the option was
available in the ordinary service.

On `0x22` the median restart through reply fell from **39.57 to 17.64 s**
and the bottom rollover from **20.96 to 9.03 s**. The restart took 25.44
seconds of service CPU across the four cores, up from 22.32. Peak service
memory across all phases rose from 23.1 to 39.3 MiB. On `0x11` the
restart fell from 25.44 to 7.60 s and peak memory rose from 21.1 to
33.4 MiB. Keep serial builds on a constrained host.

These paired runs use the same service paths as the signing cases above.
Each cell gives **serial / four-way**. Wall and total service CPU are
medians in milliseconds. Peak is the largest service process high-water
mark through that phase, in MiB. The two restarts per mode use two
different keys. Each restart total adds `serve`, `recover` and the next
signature on one key before taking the median.

<!-- table tree-builds -->
| Profile | Phase | Pairs | Wall (ms) | Service CPU (ms) | Peak (MiB) |
| --- | --- | --- | --- | --- | --- |
| 0x01 | Create | 3 | 12,785 / 3,792 | 5,542 / 6,062 | 18.9 / 31.1 |
| 0x01 | First signature | 3 | 34.0 / 23.1 | 7.05 / 7.17 | 19.7 / 32.0 |
| 0x01 | Serve | 2 | 12,820 / 3,710 | 5,578 / 6,319 | 18.3 / 30.6 |
| 0x01 | Recover | 2 | 33.3 / 25.4 | 0.40 / 0.45 | 18.9 / 31.2 |
| 0x01 | Next signature | 2 | 30.5 / 20.3 | 6.89 / 6.93 | 19.7 / 32.1 |
| 0x01 | Restart through reply | 2 | 12,883 / 3,755 | 5,585 / 6,326 | 19.7 / 32.1 |
| 0x11 | Create | 3 | 12,799 / 3,773 | 5,538 / 6,012 | 18.7 / 31.1 |
| 0x11 | First signature | 3 | 12,927 / 4,003 | 5,541 / 6,026 | 21.0 / 33.4 |
| 0x11 | Serve | 2 | 12,601 / 3,687 | 5,544 / 6,343 | 18.4 / 30.6 |
| 0x11 | Recover | 2 | 46.1 / 32.5 | 4.40 / 4.47 | 19.8 / 32.0 |
| 0x11 | Next signature | 2 | 12,796 / 3,879 | 5,579 / 6,272 | 21.1 / 33.3 |
| 0x11 | Restart through reply | 2 | 25,443 / 7,599 | 11,127 / 12,619 | 21.1 / 33.3 |
| 0x11 | Bottom rollover | 3 | 12,894 / 4,805 | 5,522 / 5,732 | 21.0 / 33.4 |
| 0x22 | Create | 3 | 16,350 / 8,430 | 11,084 / 12,168 | 19.1 / 35.4 |
| 0x22 | First signature | 3 | 33,862 / 17,174 | 22,309 / 24,674 | 23.1 / 39.3 |
| 0x22 | Serve | 2 | 22,224 / 9,040 | 11,153 / 12,712 | 18.6 / 30.9 |
| 0x22 | Recover | 2 | 40.7 / 37.0 | 8.00 / 7.92 | 20.2 / 32.6 |
| 0x22 | Next signature | 2 | 17,303 / 8,560 | 11,163 / 12,724 | 22.4 / 34.7 |
| 0x22 | Restart through reply | 2 | 39,567 / 17,638 | 22,324 / 25,444 | 22.4 / 34.7 |
| 0x22 | Block switch | 3 | 40.0 / 30.9 | 9.65 / 9.43 | 23.0 / 35.4 |
| 0x22 | Bottom rollover | 3 | 20,957 / 9,031 | 11,156 / 12,264 | 23.0 / 35.5 |
<!-- end -->

### Where the time goes

The service keeps the root slot after both creation and reload. On
`0x01` those are the only builds. The first signature and the first one
after recovery already have their tree. After 1,024 signatures the
service reports exhaustion. On `0x11` the first signature builds one
child tree. On `0x22` it builds two more slots of two trees each.
A restart on either deeper profile rebuilds only the bottom slot on
the next request because the parent certificates are already installed.
The block switch within a `0x22` slot uses a tree in memory. The next
bottom slot needs two new trees. Only work **within** one tree runs
concurrently. Supervisor recovery verifies the stored branch and rotates
the owner without building trees.

Compare the modes within each row. These are wall times on a busy
host. The earlier 22.05 s restart on `0x22` excludes runnable delay.
Subtracting runnable delays here would count
overlapping waits on different cores more than once. On `0x11` the
median serial creation took 12.80 s of wall time and 5.54 s of service
CPU. The three four-way rollovers ranged from 3.79 to 5.60 s. With
only two or three measurements per phase, differences in load and
clock speed can move the medians considerably. In particular, the
recovery and requests that use cached trees do the same work in both
modes. Their timing differences can reflect contention.

Wall time includes startup through `listening` or socket request through
the complete reply. It includes database work. The Linux process CPU
clock counts the service's user and system time across all threads.
`VmHWM` covers the process lifetime so far, including earlier phases.
PostgreSQL processes are separate from these CPU and memory figures.
These cases use height 10 only. They give no estimate for taller trees,
several roots sharing the same cores or a host with less CPU available.

### What was compared

The [paired driver](model/bench_postgres_trees.py) runs all three
signing cases above with a fresh primary and signer directories per
mode. Each pair receives the same disposable seed, context and documents.
Only [checkService](lean/postgres/CheckService.lean) accepts that seed on
stdin. Its timing mode calls [ServiceIO.main](lean/postgres/ServiceIO.lean)
with the ordinary OpenSSL provider and no tracing. It changes no rows
outside the service. The service still generates fresh directory
identities and owner tokens. Neither the seeds nor the tokens are saved
in the results.

All nine pairs of public keys and 10,286 pairs of signatures matched
byte for byte. The driver compares against a temporary copy of the
serial output and keeps a SHA-512 digest per transcript. `cylorRef offline`
verified all 20,572 signatures at the expected addresses. The independent
Python verifier checked both modes at first use, restart, block switches,
rollovers and the end of each sweep. At those points the driver also
checked the database generation, version and next position at every
level. Every signature carried the exact installed certificate prefix.
At each bottom rollover only the last certificate changed.

[Service.rootKeys](lean/postgres/CylorService.lean) calls the slot builder
on the root during both `create` and `serve`. `Authority.serveOwner` gives
the same function to [Session.keysOf](lean/crypto/CylorSigner.lean) for
cache misses. Lean [checks the shared four-way callback](lean/postgres/ServiceIO.lean)
against [Local.scheduled_slot](lean/crypto/CylorLocal.lean). It combines
[slotKeysUsing_related](lean/Cylor/SigningKeys.lean) with
[fourWay_sound](lean/crypto/TreeJobs.lean). Assuming each provider call
throws or returns the model digest and waiting on a task returns that
job's result, a successful build gives the entire serial slot including
authentication paths. Workers receive no store, signing session or
stateful test tracer. They join before the service uses the slot.
The theorem covers the returned slot. The checks below exercise the
ordering of effects in the running service.

### Interruptions and ownership

The [four-way process tests](model/test_postgres_trees.py) passed all
six [recovery cases](RECOVERY.md) and an extra `0x11` case. The
[recorded run](bench/postgres/trees/recovery.txt) also repeated the
serial ownership test. Each XMSS entry follows commit, reservation
acknowledgement and the ownership check. No physical tree and leaf
pair repeated within a root, including after restart.

- The driver observed four threads accruing CPU during the first
  child build and stopped the whole process. Killing it left the next
  position at zero. On a second live build the test administrator changed
  the owner generation in SQL. The resumed worker halted without a
  reservation, XMSS call or publication.
- Killing the signer after reservation spent parent 0. Replacing the
  owner after XMSS returned for parent 1 prevented activation. The new
  owner used parent 2. The separate activation test killed the service
  on either side of installation and checked exact certificate reuse
  after a committed activation.
- The owner published at `2/0`. Losing ownership after signing at `2/1`
  left that position spent and no new row. The recovered owner published
  at `2/2` with the same certificate. Python authenticated ordinals 2,048
  and 2,050. Both retries returned the stored bytes with no new write
  or XMSS call.

The existing [supervisor requirements](POSTGRES.md#start-stop-and-recovery) still apply. A
generation change can prevent a stale commit. It cannot recall a call
that passed its last ownership check. The supervisor must exclude the old
signer and establish primary freshness before recovery.

### Reproduce the comparison

Use Linux with the [service dependencies](POSTGRES.md), four service
cores, one database core and at least one more for the driver. The
driver checks Linux CPU topology to keep the three roles on separate
physical cores. It copies both executables before timing so a rebuild
cannot change either program halfway through a comparison.

```sh
make -C security bench-postgres-trees
make -C security postgres-trees-recovery
make -C security postgres postgres-recovery
make -C security bench-postgres-check
```

Only the last command is a quick check of recorded results. It validates
the matched transcripts, phases, verification counts, certificate changes
and durability settings and regenerates the table in memory.
The first command writes new measurements under
`security/.build/bench/postgres/trees/results`. To update the
[recorded runs](bench/postgres/trees), copy each complete
`sign-PROFILE.FILESYSTEM.json` there as `sign-PROFILE.json`, run
`make -C security bench-postgres-report` and review the interpretation.
The run of `make -C security postgres postgres-recovery` passed all
ten contract scenarios, the reader and process tests, and all six
serial recovery cases. These are resource measurements and recovery
tests. They give no security level.

We recorded the following two commands concurrently after building
`checkService` and `cylorRef`. Other work, including the service checks,
shared the machine. The serial mode ran first in each pair, pinned to
the first listed CPU. The four-way mode could use all four. The host
had 20 cores with one thread per core, including eight performance cores numbered 0
to 7. All six primaries and signer files used ext4 on the CT1000P310SSD8
NVMe drive. PostgreSQL and libpq were 17.12. `fsync`, synchronous commit
and full-page writes were on. The raw files include the exact build,
CPU sets, server settings and load at each mode's start and end.
These measurements preceded the automated topology check and executable
copies. We checked the host topology and both binary hashes separately.

```sh
python3 -B security/model/bench_postgres_trees.py sign-0x22 --cpus 0,1,2,3 --pg-cpu 11
python3 -B security/model/bench_postgres_trees.py sign-0x11 sign-0x01 --cpus 4,5,6,7 --pg-cpu 15
```

Use `--store DIR` to select storage and `--drive TEXT` if sysfs cannot
identify it.

## Histories

These runs and the [original memory figures](#resident-memory) used
list storage and predate the [archive budget](POSTGRES.md#archive-budget).
Each history has one revision 2 application and 32-byte documents.
Publication includes reservation, signing, verification, committing the
row and returning the package. Each full audit receives every document
and package from genesis with the full-prefix flag. It includes durable
reader writes. Packages are already in the client, so fetching rows
costs extra. The [summary](bench/postgres/summary.json) gives `read_ms`
for that request.

Elapsed gives median / p95 / p99 for ordinary publication and all audit
steps. Publication leaves first use, block switches and rollovers in
`publish_ms.pauses_ms`. Omitted counts uncertain samples in the remaining
series. Wall includes runnable delay. The summary gives a total for a
whole history only when **every** request, pauses included, passes the
cutoff.

**Switch to reader** times one `checkpoint` after each change of reader.
The first switch goes from archive to compact. It includes releasing
the whole cached archive as well as authenticating the one compact
record. The second goes from compact back to archive, reloading and
authenticating every retained record. These figures apply to that order
of operations. They cannot tell us the cost of opening a compact reader
on its own.

All six audits verified their full prefixes. Every series lost at least
one timing to the cutoff, so there are no whole-history totals.
Both switch timings on `0x11`, the first publication on `0x01` and the
block switch during publication on `0x22` also failed the cutoff.

<!-- table audits -->
| Profile | Operation | Rows | Omitted | Elapsed (ms) | Service CPU (ms) | Backend CPU (ms) | Wall (ms) | Switch to reader (ms) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0x01 | publish | 1024 | 676 | 37.9 / 53.7 / - | 13.6 | 1.37 | 58.8 | - |
| 0x01 | compact | 1024 | 234 | 19.0 / 25.7 / 29.3 | 7.31 | 0.79 | 28.5 | 54.5 |
| 0x01 | archive | 1024 | 197 | 19.4 / 27.4 / 36.6 | 7.25 | 0.70 | 28.0 | 5,592 |
| 0x11 | publish | 4096 | 1168 | 51.7 / 91.0 / 111 | 20.7 | 2.10 | 59.8 | - |
| 0x11 | compact | 4096 | 1149 | 30.3 / 38.7 / 54.5 | 12.5 | 1.31 | 32.9 | - |
| 0x11 | archive | 4096 | 1345 | 29.7 / 45.9 / 55.4 | 11.6 | 1.23 | 32.7 | - |
| 0x22 | publish | 2048 | 1057 | 70.7 / 106 / 123 | 33.2 | 2.61 | 82.9 | - |
| 0x22 | compact | 2048 | 410 | 32.6 / 40.4 / 52.0 | 19.6 | 1.47 | 44.9 | 282 |
| 0x22 | archive | 2048 | 110 | 30.5 / 36.7 / 41.2 | 17.4 | 1.29 | 36.8 | 30,871 |
<!-- end -->

### Growth with history length

Each cell gives **elapsed ms / service MiB / PostgreSQL backend MiB**.
Time is the median of up to 64 ordinary requests ending at that count.
Memory is resident size after the last request. The slope fits elapsed
time against rows already processed across all ordinary requests. It
includes the cost of walking disclosure links, which varies with the
position in a slot. It is descriptive over the measured interval.

<!-- table lengths -->
| Profile | Operation | 128 | 512 | 1,024 | Final if longer | Time slope (µs/row) |
| --- | --- | --- | --- | --- | --- | --- |
| 0x01 | publish | 37.4 / 19.9 / 28.3 | 37.9 / 19.9 / 34.8 | 38.3 / 19.9 / 40.5 | - | -0.78 |
| 0x01 | compact | 17.4 / 20.4 / 42.3 | 18.7 / 20.4 / 46.2 | 20.9 / 20.4 / 50.7 | - | 5.217 |
| 0x01 | archive | 16.1 / 48.0 / 50.7 | 19.6 / 132 / 50.9 | 25.9 / 244 / 52.6 | - | 8.232 |
| 0x11 | publish | 41.8 / 21.9 / 31.5 | 50.1 / 21.9 / 40.6 | 46.9 / 21.9 / 51.4 | 58.5 / 21.9 / 114 | 1.626 |
| 0x11 | compact | 27.9 / 22.4 / 117 | 28.2 / 22.4 / 121 | 33.3 / 22.4 / 129 | 33.9 / 22.4 / 147 | -1.026 |
| 0x11 | archive | 44.7 / 77.1 / 147 | 29.3 / 244 / 147 | 28.6 / 466 / 147 | 33.6 / 1,801 / 154 | -0.562 |
| 0x22 | publish | 63.9 / 24.3 / 33.9 | 68.5 / 24.3 / 45.7 | 68.7 / 24.3 / 61.0 | 68.9 / 24.3 / 91.6 | 2.224 |
| 0x22 | compact | 31.8 / 24.8 / 96.0 | 31.7 / 24.8 / 105 | 29.9 / 24.8 / 110 | 34.2 / 24.8 / 119 | 2.366 |
| 0x22 | archive | 26.7 / 108 / 120 | 27.6 / 360 / 130 | 28.8 / 696 / 137 | 32.9 / 1,368 / 151 | 3.422 |
<!-- end -->

The test store rewrites its image on every commit. PostgreSQL updates
the affected rows. We took the final 64 records measured on the test
store on ext4 and kept only positions that passed the timing cutoff on
both stores. The medians in each row use those same matched positions.
The test store has no history case for `0x11`.

<!-- table overlap -->
| Profile | Operation | Ending at | Matched | Service (ms) | Test store (ms) |
| --- | --- | --- | --- | --- | --- |
| 0x01 | publish | 512 | 22 | 37.9 | 444 |
| 0x01 | compact | 512 | 62 | 18.7 | 14.6 |
| 0x01 | archive | 512 | 62 | 19.6 | 247 |
| 0x22 | publish | 256 | 23 | 62.6 | 635 |
| 0x22 | compact | 256 | 50 | 31.9 | 20.9 |
| 0x22 | archive | 256 | 64 | 27.3 | 341 |
<!-- end -->

### Bridges

Every attempt uses a new compact reader that already holds record zero.
The next request carries a later record and the ordered skip entries
between them. Zero skips is an ordinary link. A positive gap advances
the count and leaves the verified prefix at one. The offline comparison
checks both endpoints. A bridge cannot verify the omitted signatures.

Reader times give median and range over up to five requests per gap.
Comparison is median elapsed in a separate `cylorRef offline`. Peaks
are cumulative through that gap on a fresh service and backend after the
audits. Each gap also changes the endpoint's address.
All bridge verdicts passed. For gaps of 64, 256 and 1,022 on `0x11`,
all five reader timings exceeded the uncertainty limit. The other
profiles provide measurements at those lengths. A single kept sample
at a long gap gives no information about variability.

<!-- table bridges -->
| Profile | Skipped | Proof bytes | Kept | Reader (ms) | Service CPU (ms) | Compare (ms) | Service MiB | Backend MiB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0x01 | 0 | 0 | 5 | 16.3 (15.1 to 20.1) | 4.78 | 8.01 | 20.6 | 28.8 |
| 0x01 | 1 | 68 | 5 | 17.1 (15.8 to 22.3) | 5.03 | 8.27 | 20.6 | 29.1 |
| 0x01 | 4 | 272 | 5 | 22.0 (15.5 to 25.1) | 4.72 | 8.04 | 20.6 | 29.3 |
| 0x01 | 16 | 1088 | 5 | 16.2 (15.7 to 21.6) | 5.02 | 8.34 | 20.6 | 29.5 |
| 0x01 | 64 | 4352 | 5 | 20.6 (16.5 to 23.1) | 5.89 | 9.09 | 20.6 | 29.8 |
| 0x01 | 256 | 17408 | 5 | 20.7 (20.4 to 22.2) | 9.56 | 12.9 | 20.7 | 29.9 |
| 0x01 | 510 | 34680 | 5 | 26.3 (25.4 to 27.3) | 14.1 | 17.7 | 21.7 | 30.2 |
| 0x01 | 1022 | 69496 | 5 | 38.8 (34.8 to 41.5) | 23.6 | 27.6 | 24.2 | 30.4 |
| 0x11 | 0 | 0 | 4 | 30.7 (29.1 to 31.2) | 10.5 | 17.0 | 22.0 | 37.0 |
| 0x11 | 1 | 72 | 5 | 29.9 (23.9 to 31.3) | 10.2 | 17.0 | 22.0 | 37.6 |
| 0x11 | 4 | 288 | 5 | 27.9 (26.0 to 32.6) | 10.1 | 16.8 | 22.0 | 38.1 |
| 0x11 | 16 | 1152 | 4 | 28.0 (26.6 to 31.2) | 10.2 | 17.1 | 22.0 | 38.4 |
| 0x11 | 64 | 4608 | 0 | - | - | 19.4 | 22.0 | 38.9 |
| 0x11 | 256 | 18432 | 0 | - | - | 22.9 | 22.1 | 39.2 |
| 0x11 | 510 | 36720 | 3 | 40.8 (39.0 to 43.2) | 21.3 | 27.4 | 22.2 | 39.5 |
| 0x11 | 1022 | 73584 | 0 | - | - | 37.4 | 24.9 | 39.9 |
| 0x11 | 2046 | 147312 | 1 | 66.4 | 47.4 | 52.7 | 30.1 | 40.3 |
| 0x11 | 4094 | 294768 | 1 | 99.3 | 81.8 | 86.6 | 40.0 | 40.8 |
| 0x22 | 0 | 0 | 5 | 26.2 (25.7 to 31.5) | 14.0 | 23.7 | 23.8 | 33.2 |
| 0x22 | 1 | 76 | 5 | 26.2 (25.4 to 27.7) | 14.0 | 23.6 | 23.8 | 34.2 |
| 0x22 | 4 | 304 | 5 | 25.8 (25.0 to 27.1) | 14.2 | 23.9 | 23.8 | 35.0 |
| 0x22 | 16 | 1216 | 5 | 26.7 (26.1 to 28.0) | 14.5 | 24.4 | 23.8 | 35.9 |
| 0x22 | 64 | 4864 | 5 | 28.5 (27.7 to 31.4) | 15.7 | 25.4 | 23.8 | 36.6 |
| 0x22 | 256 | 19456 | 5 | 31.7 (31.3 to 35.0) | 19.2 | 28.8 | 23.9 | 37.3 |
| 0x22 | 510 | 38760 | 5 | 41.0 (40.1 to 44.7) | 23.9 | 33.8 | 23.9 | 38.0 |
| 0x22 | 1022 | 77672 | 5 | 49.6 (46.9 to 50.2) | 34.2 | 44.5 | 26.1 | 38.5 |
| 0x22 | 2046 | 155496 | 5 | 71.3 (65.6 to 72.4) | 54.5 | 65.2 | 31.6 | 39.2 |
<!-- end -->

## Resident memory

Peak MiB by process. The history case includes publication, both audits,
reader reopen and bridges. The service and its persistent database
connection each have their own high-water mark. PostgreSQL maps shared
pages into several processes. Adding the columns would count those pages
more than once and mix peaks from different times.

Here is how the service peak develops within one process. Each column
includes all earlier phases of that process. Compact and archive audits
keep the same reader open throughout. The last column includes reloading
and rechecking the entire archive after a switch.

<!-- table history-peaks -->
| Profile | Records | Published | Compact | Archive | Archive reopened |
| --- | --- | --- | --- | --- | --- |
| 0x01 | 1024 | 19.9 | 20.4 | 244 | 281 |
| 0x11 | 4096 | 21.9 | 22.4 | 1,801 | 2,095 |
| 0x22 | 2048 | 24.3 | 24.8 | 1,368 | 1,590 |
<!-- end -->

In that build the checkpoint held every document and package in memory
as [byte lists](lean/Cylor/Encoding.lean). The archive audit grew service RSS by
224, 445 and 672 KiB per record respectively, about 24 bytes per package
byte on these inputs. At reopen the database query
also fetched all retained packages in hex, and the [libpq adapter](lean/postgres/native.c)
copied the result into Lean strings. Switching to a
compact reader after an archive need not bring the process's RSS back
down. The compact audit above ran **before** the archive audit.

For signing, peaks cover the long run and the restarted processes.
For histories they include both the initial service and the new process
used for bridges. The summary also includes peaks of the autovacuum
and logical replication launchers.

<!-- table peaks -->
| Case | Profile | Service | Backend | Primary | Checkpointer | Background writer | WAL writer |
| --- | --- | --- | --- | --- | --- | --- | --- |
| sign | 0x01 | 19.5 | 24.9 | 28.7 | 5.70 | 6.96 | 9.71 |
| history | 0x01 | 281 | 52.6 | 29.0 | 5.79 | 7.21 | 9.88 |
| sign | 0x11 | 21.0 | 26.2 | 29.0 | 5.71 | 7.41 | 9.72 |
| history | 0x11 | 2,095 | 158 | 28.8 | 127 | 7.63 | 9.73 |
| sign | 0x22 | 22.9 | 27.3 | 28.8 | 23.0 | 7.36 | 9.61 |
| history | 0x22 | 1,590 | 156 | 28.7 | 85.5 | 7.79 | 9.65 |
<!-- end -->

## Packed archives

This first comparison measured the packed loader.
The [next experiment](#large-archive-documents) uses that packed service
as its baseline.

**Adopt packed records and batched loads for the service.** Across
the original three histories, the service used 86% to 93% less peak
memory on reopen. On `0x11`, auditing 4,096 records left 112 MiB
resident instead of 1,801 MiB. A fresh process peaked at 120 MiB
instead of 1,816 MiB on reopen. PostgreSQL still needs its own
allowance. Its backend peaked at 120 MiB on the packed run and
128 MiB on the baseline.

The price is more work per byte. On the 32-byte documents, median
service CPU to reopen rose 0.9% to 2.5%. The single full audits used
6% to 9% more service CPU. Returning to compact cost much less CPU,
from 302 to 26 ms on `0x11`. Archive reopen still blocks the next
request for tens of seconds on the two larger profiles. Use compact
when keeping just the head, coverage and conflict evidence suffices.

### Where the bytes go

The [baseline](baselines/835951a.tar.gz)
already enforces the archive budget. It loads each table in one query.
The libpq result overlaps its copy as Lean strings. Those strings then
overlap the decoded data. A list node per byte stays live as long as
the reader does. The stored and verified checkpoints can share payloads
even in that implementation.

The packed build made two changes together.

1. After admission, [three cursors](lean/postgres/CylorPostgres.lean)
   read gaps, records and conflicts in order, one cursor at a time in
   the same read-only snapshot. Each fetch holds at most 16 rows of
   text. This adds round trips. A row can include two large documents
   and a bridge. Sixteen rows is a count limit, with no fixed byte cost.
2. The [shared reader](lean/Cylor/Reader.lean) packs documents and
   packages in byte arrays. The backend also packs conflict bridges.
   The service passes the same record through the stored checkpoint,
   restart image and verified entries. It compares lengths and bytes
   in place. Lean proves that comparison agrees with equality and checks
   both byte conversions, the size used for charging and reconstruction
   of a record. The [verifier](lean/Cylor/Packages.lean) unpacks each
   document once and shares that list across its length, signature
   and hash checks. A large document can require substantial space for
   hex decoding, lists, hash inputs and arrays during one request.

The [service](lean/postgres/CylorService.lean) releases the previous
reader before an uncached load. It checks the counts and coverage,
[authenticates every retained record](lean/Cylor/Receive.lean) and
compares the full reconstructed checkpoint before caching or reporting
it. Conflict evidence remains separate from the verified prefix.
The packed bytes, commitments, verified endpoints, list nodes, gaps
and evidence still grow with the history. The comparison measures
the combined change and gives no separate saving for either step.

### Matched measurements

The three original histories use 32-byte documents. The additional
`0x01` case uses 17 documents of 1 MiB each to cross a fetch boundary
at the service's document limit. In every case the document repeats
the eight-byte big-endian index. These inputs compress well in PostgreSQL.

Each case uses a private PostgreSQL 17 primary and one disposable root.
The baseline publishes once. `cylorRef offline` checks every package
and predecessor, and Python independently checks the first, middle and
last. The driver keeps the inputs outside the service and records
their SHA-256 digest and final commitment. A compact reader and both
archives take these exact bytes from genesis with full coverage required.
Every checkpoint must match the expected version, head, next ordinal,
prefix, adoption, gaps, retained count and conflict count.

RSS is Linux `VmRSS` in MiB after one full archive audit per build.
Each has its own process, backend and reader ID. Audit CPU includes
reader creation, all receives and the final checkpoint. The baseline
audits first. Peak is the largest `VmHWM` in MiB through the archive
switch in three **other** fresh processes per build. It includes
startup, recovery and opening the compact reader. The files are warm.
The compact column is median service RSS after switching back. The
allocator can keep freed pages resident, so plan for the largest
archive opened since startup.
The original cumulative peaks above also include publication and both
audits in the same process, so compare builds within this table.
PostgreSQL figures cover the connected backend only. Shared mappings
and different peak times prevent adding the two process peaks.

<!-- table archive-memory -->
| Profile | Records | Build | Service RSS | Service peak | Backend RSS | Backend peak | Service RSS back on compact | Audit service CPU (s) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0x01 | 1024 | baseline | 245 | 251 | 43.4 | 44.4 | 251 | 8.10 |
| 0x01 | 1024 | packed | 35.2 | 36.0 | 43.8 | 40.6 | 31.7 | 8.59 |
| 0x11 | 4096 | baseline | 1,801 | 1,816 | 115 | 128 | 1,816 | 54.5 |
| 0x11 | 4096 | packed | 112 | 120 | 115 | 120 | 51.8 | 59.1 |
| 0x22 | 2048 | baseline | 1,368 | 1,376 | 94.5 | 98.9 | 1,376 | 42.1 |
| 0x22 | 2048 | packed | 86.6 | 91.1 | 94.3 | 95.1 | 38.3 | 45.8 |
| 0x01 (1 MiB) | 17 | baseline | 521 | 519 | 28.3 | 51.0 | 517 | 3.77 |
| 0x01 (1 MiB) | 17 | packed | 127 | 153 | 28.2 | 34.1 | 101 | 4.20 |
<!-- end -->

Each pair opens the same stored reader in both builds. After recovery
the driver opens compact, requests the archive checkpoint, then requests
compact again. Only the last two requests are timed. Pairs use archive
IDs 2, 3 and 2. The baseline runs first in pairs one and three and the
packed service runs first in pair two. Going back to compact includes
dropping the whole archive and verifying one compact record.

Times are **baseline / packed**, in milliseconds. Compare process CPU
and adjusted elapsed first. Adjusted elapsed subtracts runnable delay
using the [original method](#what-the-driver-counts). Its median uses
only the pairs with at most 1% uncertainty in both samples. The table
gives that count out of three. A dash means no pair qualified.
Service CPU, backend CPU and raw wall give medians of **all three**
requests per direction, including samples in doubt. Raw wall includes
scheduling delays and can move independently of CPU. Three pairs cannot
establish tail latency. All 24 pairs qualified in the recorded runs.

<!-- table archive-switches -->
| Profile | Switch to | Service CPU | Backend CPU | Pairs kept | Adjusted elapsed | Raw wall |
| --- | --- | --- | --- | --- | --- | --- |
| 0x01 | archive | 6,693 / 6,757 | 27.3 / 17.9 | 3 | 6,715 / 6,777 | 6,715 / 6,778 |
| 0x01 | compact | 45.6 / 11.1 | 0.68 / 0.56 | 3 | 46.7 / 11.8 | 46.7 / 11.8 |
| 0x11 | archive | 44,799 / 45,902 | 238 / 138 | 3 | 44,981 / 46,040 | 45,076 / 46,100 |
| 0x11 | compact | 302 / 25.9 | 0.94 / 0.90 | 3 | 303 / 27.1 | 303 / 27.2 |
| 0x22 | archive | 36,193 / 36,594 | 169 / 101 | 3 | 36,337 / 36,698 | 36,339 / 36,802 |
| 0x22 | compact | 239 / 29.4 | 0.95 / 0.76 | 3 | 241 / 30.6 | 241 / 30.6 |
| 0x01 (1 MiB) | archive | 1,854 / 2,019 | 18.4 / 41.5 | 3 | 1,895 / 2,051 | 1,895 / 2,051 |
| 0x01 (1 MiB) | compact | 166 / 127 | 3.89 / 3.79 | 3 | 170 / 130 | 170 / 130 |
<!-- end -->

With 17 MiB of documents the peak fell from 519 to 153 MiB.
Audit service CPU rose from 3.77 to 4.20 seconds, and median service
CPU on reopen rose from 1.85 to 2.02 seconds. The database backend
also used more CPU on reopen, 41.5 ms against 18.4 ms.
The same byte budget can admit very different workloads.

### Repeat the archive comparison

Use Linux with the [service dependencies](POSTGRES.md), the bundled
[baseline sources](baselines/README.md) and three separate physical cores.
The [driver](model/bench_archives.py) builds each archived baseline in a temporary directory, then copies both services
and the offline verifier before starting the cases.

```sh
make -C security bench-postgres-archives
make -C security bench-postgres-check
```

The first command is opt-in and runs the four cases sequentially.
The second checks the [recorded samples](bench/postgres/archives)
and tables without PostgreSQL. For a report on new builds, update the labels and interpretation to identify
the tested revisions. Copy the complete
`CASE.FILESYSTEM.json` files from
`security/.build/bench/postgres/archives/results` as `CASE.json`
into that directory, then run `make -C security bench-postgres-report`
and review the interpretation.

On the integrated service, `make -C security postgres postgres-recovery`
passed all four service tests and seven serial recovery
tests. The service tests include the ten contract scenarios,
reader pins, exact and over-budget archives, damaged records and offline
checks of the next signature. The [interruption test](RECOVERY.md#interrupted-archive-load)
stopped a load between batches without exposing a checkpoint.
`make -C security postgres-trees-recovery` also passed all eleven
tests, including this interruption with the four-way builder selected.

The recorded runs used the [same host and storage](#recorded-runs),
libpq 18.7 and PostgreSQL 17.12 with flushed commits. The raw files
include the environment, CPU placement, load, executable hashes, initial
and final audit memory, audit clocks in seconds and both directions of
every switch. All cases used the same reviewed source (`8df3cbd`),
three executable hashes and serial tree builds.

We ran the four cases concurrently on separate efficiency cores
while other work shared the host. Use the same cores for comparisons
within each row. The original signing and history measurements above
used different CPU assignments. To repeat this layout on the benchmark
host, run `make -C security bench-postgres-build` first and start the
following commands together from the repository root.

```sh
taskset -c 9,8,10 python3 -B security/model/bench_archives.py history-0x11 --cpu 9 --pg-cpu 8
taskset -c 12,13,11 python3 -B security/model/bench_archives.py history-0x22 --cpu 12 --pg-cpu 13
taskset -c 16,17,14 python3 -B security/model/bench_archives.py history-0x01 --cpu 16 --pg-cpu 17
taskset -c 18,19,15 python3 -B security/model/bench_archives.py large-0x01 --cpu 18 --pg-cpu 19
```

## Large archive documents

**Limit fetches by bytes and decode directly.** For 17 one-MiB
documents, the service peak on reopen fell **49%**, from 151 to
76.5 MiB, with every record authenticated. Median service CPU fell
from 2.09 to 0.92 seconds. Median backend CPU rose from 44.5 to
56.4 ms. The extra database work is small compared with the saving
on the service. The 153 MiB figure above came from an earlier run.

**Size the service for receiving documents too.** In the bounded loader experiment
the full audit of these 17 records peaked at 138 MiB, down only
slightly from 143 MiB.
It left 96 MiB resident. The [next experiment](#auditing-large-documents)
measures request decoding, verification and writing separately.

The [admission query](lean/postgres/CylorPostgres.lean) returns the
largest record and conflict charges alongside the original total,
before any payload fetch. Each table uses the largest number of rows
up to 16 whose maximum combined charge fits 1 MiB. An oversized row
travels alone, including both signed records and the bridge of a
conflict. One large row can reduce the batch size for the entire
table. The other tables keep their own batch sizes. The target covers
charged bytes. Hex expansion, metadata and allocator overhead need
additional memory. These cases use uniform document sizes. Keep the
simple bound for mixed sizes too. It adds at most one fetch per row,
and the measured backend cost gives little reason to add a second
pass over individual lengths.

[PostgreSQL hex](lean/postgres/Pg.lean) goes straight into packed
documents, packages and bridges. The adapter rejects odd lengths and
non-lowercase hex, and preserves the difference between a null bridge
and an empty one. The verifier still uses a document list. Two Lean
compiler rewrites share the [final field of a frame](lean/Cylor/Encoding.lean)
and [fill a byte array](lean/Cylor/Wire.lean) without an intermediate
list. Both are proved equal to the original definitions. The proof
audit pins both results alongside the existing byte and equality proofs.

### Memory during a large reopen

The reader keeps **17,983,433 bytes** of packed documents and packages.
Add 17 commitments, indexes and ordinals for the
[17,986,153-byte charge](POSTGRES.md#archive-budget). The checkpoint
and verified endpoints also have in-memory structures. The process
started near 19 MiB before reading the records.

The [Linux probe](lean/postgres/ArchiveProbe.lean) opens the same
archive in a fresh process for each build, starting without a compact
reader. It reads service `VmRSS` and `VmHWM` in MiB at the boundaries
below and resets the high-water mark after each sample with
`/proc/self/clear_refs` mode 5. First RSS is the first sample at that
boundary. Each peak covers the interval since the preceding sample,
including pages still resident. The figures cannot be added or read
as counts of allocated bytes.

<!-- table load-phases -->
| Build | Boundary | Samples | First RSS | Highest interval peak |
| --- | --- | --- | --- | --- |
| packed | start | 1 | 19.3 | 19.3 |
| packed | fetch | 2 | 86.0 | 142 |
| packed | decoded | 2 | 142 | 150 |
| packed | loaded | 1 | 142 | 142 |
| packed | verified | 1 | 143 | 143 |
| bounded | start | 1 | 19.2 | 19.2 |
| bounded | fetch | 17 | 25.2 | 42.3 |
| bounded | decoded | 17 | 26.2 | 43.3 |
| bounded | loaded | 1 | 43.3 | 43.3 |
| bounded | verified | 1 | 76.3 | 76.3 |
| packed replay | start | 1 | 19.3 | 19.3 |
| packed replay | fetch | 1 | 85.9 | 85.9 |
| packed replay | unhex | 1 | 126 | 134 |
| packed replay | pack | 1 | 126 | 126 |
<!-- end -->

- `start` precedes the record cursor. `fetch` includes the libpq
  result and its copy into Lean strings. The first 16 rows with the packed loader
  raised RSS by 66.7 MiB. The first single row raised it by 6 MiB.
- `decoded` follows conversion and packing of each batch. With the packed loader
  the first batch peaked at 150 MiB. In a separate packed replay,
  converting just its first document from hex to a list peaked at
  134 MiB. Packing that list into one MiB reused resident pages,
  with RSS at 126 MiB before and after. The new path combines those
  operations and reached 43.3 MiB after all 17 batches.
- `loaded` follows rollback of the read-only snapshot, before
  authentication. `verified` follows a matching checkpoint reply.
  The new process grew another 33 MiB during this last interval.
  Reusing memory from conversion can hide verification allocations
  in the old process. The separate replay shows only its first four
  boundaries here. The [raw samples](bench/postgres/loads/phases.json)
  include the rest. For documents admitted by the service the
  existing one-MiB limit bounds the size of each temporary document
  list. Keep the proved verifier and address the larger audit peak
  first.

### Matched switches from the packed service

These use the [same input sizes and schedule](#matched-measurements) as
the four earlier cases. The probe runs separately. Each audit starts
a service, and the three switch pairs each start fresh services and
backends. Audit columns pair final RSS with peak through the audit.
Reopen peaks include startup, recovery, a compact open and the switch
to archive. The last RSS column follows the return to compact.
All memory is in MiB. The database columns cover one backend.
Keep service and database budgets separate.

On the three 32-byte workloads the service reopen peaks changed by
less than 1 MiB. Audit RSS rose by 2 to 3 MiB. Service CPU fell for
all three audits and by 10% to 12% on reopen. Even after this saving,
reopening 4,096 records took over 41 seconds of service CPU. Plan
reader switches accordingly.

<!-- table load-memory -->
| Profile | Records | Build | Service audit RSS / peak | Service reopen peak | Backend audit RSS / peak | Backend reopen peak | Service RSS back on compact | Audit service CPU (s) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0x01 | 1024 | packed | 35.3 / 35.3 | 36.1 | 43.2 / 43.2 | 40.7 | 31.8 | 8.69 |
| 0x01 | 1024 | bounded | 37.4 / 37.4 | 35.8 | 43.7 / 43.7 | 40.7 | 31.5 | 7.99 |
| 0x11 | 4096 | packed | 112 / 112 | 120 | 115 / 115 | 116 | 51.8 | 63.0 |
| 0x11 | 4096 | bounded | 114 / 114 | 119 | 114 / 114 | 115 | 51.7 | 53.9 |
| 0x22 | 2048 | packed | 86.7 / 86.7 | 91.1 | 94.6 / 94.6 | 95.0 | 38.3 | 50.7 |
| 0x22 | 2048 | bounded | 88.9 / 88.9 | 90.6 | 92.6 / 92.6 | 95.0 | 38.1 | 44.8 |
| 0x01 (1 MiB) | 17 | packed | 128 / 143 | 151 | 28.7 / 38.8 | 34.5 | 98.7 | 4.25 |
| 0x01 (1 MiB) | 17 | bounded | 96.0 / 138 | 76.5 | 28.7 / 38.8 | 34.8 | 60.6 | 3.25 |
<!-- end -->

Times in milliseconds are **packed / bounded**. Service CPU, backend
CPU and raw wall retain all three samples in each median. Adjusted
elapsed drops the pair when either runnable-delay estimate exceeds
the 1% uncertainty rule. **17 of 24 pairs qualified.** All seven
omissions were on the two `0x01` workloads. Only one pair in each
direction qualified on the one-MiB case. With 32-byte documents on
`0x01`, raw wall time to open the archive rose despite the CPU saving.
The one usable adjusted pair cannot establish a wall-time improvement.

<!-- table load-switches -->
| Profile | Switch to | Service CPU | Backend CPU | Pairs kept | Adjusted elapsed | Raw wall |
| --- | --- | --- | --- | --- | --- | --- |
| 0x01 | archive | 6,953 / 6,106 | 22.2 / 20.9 | 1 | 6,916 / 6,230 | 7,284 / 8,081 |
| 0x01 | compact | 11.6 / 10.3 | 0.76 / 0.80 | 2 | 12.5 / 11.5 | 12.7 / 12.0 |
| 0x11 | archive | 46,466 / 41,378 | 159 / 143 | 3 | 46,635 / 41,537 | 46,703 / 41,543 |
| 0x11 | compact | 25.8 / 24.2 | 0.93 / 0.94 | 3 | 27.4 / 25.7 | 27.8 / 25.7 |
| 0x22 | archive | 38,547 / 34,597 | 114 / 103 | 3 | 38,658 / 34,691 | 38,661 / 34,696 |
| 0x22 | compact | 30.6 / 28.1 | 0.91 / 0.81 | 3 | 32.1 / 29.1 | 32.5 / 29.1 |
| 0x01 (1 MiB) | archive | 2,088 / 919 | 44.5 / 56.4 | 1 | 2,066 / 969 | 2,159 / 984 |
| 0x01 (1 MiB) | compact | 127 / 55.2 | 4.34 / 3.13 | 1 | 130 / 60.0 | 234 / 58.8 |
<!-- end -->

### Repeat the large document comparison

The timed code (`fa84f92`)
and probe build (`b6dfb5d`)
use the same service changes. Both use [the packed baseline](baselines/d3df04d.tar.gz).
The [raw files](bench/postgres/loads) call the builds `baseline` and
`packed` respectively for the packed and bounded loaders. They include
source revisions, binary hashes, CPU assignments, database settings,
all switch samples and audit clocks. The host ran Lean 4.15.0,
libpq 18.7 and PostgreSQL 17.12 on ext4. As in the first comparison,
the four cases ran concurrently on separate efficiency cores while
other work shared the machine.

Use Linux with three physical cores, access to the process's own
`/proc` counters, and the packed baseline sources. The long target
runs the four cases sequentially, then builds two temporary services
with the probe entry point. For the recorded concurrent layout, add
`--from-packed` to the
[four commands above](#repeat-the-archive-comparison). Repeat the
`large-0x01` command separately with the same options and `--phases`.

```sh
make -C security bench-postgres-loads
make -C security bench-postgres-check
```

The second command checks recorded files and tables offline. To
refresh them, copy the five complete `NAME.FILESYSTEM.json` files
from `security/.build/bench/postgres/loads` to
`security/bench/postgres/loads/NAME.json`, then run
`make -C security bench-postgres-report` and review the conclusions.

`make -C security postgres postgres-recovery` passed all four service
tests and eight serial recovery tests. They cover the
[budget and evidence checks](POSTGRES.md#archive-budget), same-length
damage to the oldest record and [interrupted loads](RECOVERY.md#interrupted-archive-load)
across both row and byte boundaries. Python verified the next signature
offline. The 12 parallel recovery tests and 10 client tests also passed,
as did `make -C security lean crypto`. After integrating the concurrent
proof changes, the audit covered 663 required theorems.

## Auditing large documents

**Use the direct hex conversions on receipt.** For 17 one-MiB
documents, the service peak fell **42%**, from 137.4 to 79.4 MiB.
The audit took 1.58 seconds of service CPU, down from 3.16 seconds.
Its connected PostgreSQL backend peaked at 38.4 MiB in both builds.
Reopening in another process still peaked at 76.5 MiB in the service.
These are separate process peaks and can include shared pages.

The [bounded loader](baselines/f946e2e.tar.gz)
already kept records packed between requests. The largest peak during
receipt came just before the database insert. The old adapter unpacked
the record to a list of bytes and created two characters per byte in
another list to build a hex parameter. On input it converted incoming
hex to lists before packing the same bytes again.

The [wire adapter](lean/postgres/ServiceIO.lean) now decodes the
document, package and optional bridge directly into byte arrays using
the strict [PostgreSQL hex decoder](lean/postgres/Pg.lean). It handles
the wire's dash and dot separately. The [storage adapter](lean/postgres/CylorPostgres.lean)
emits lowercase hex directly from the packed bytes of each record and
any conflict bridge. It still reads the returned row and checks it
against the decision before committing. A conflict writes both endpoints.

The service changes are confined to the adapters. The reader, frame constructors,
signature checks, charge calculation and transaction order are unchanged.
`Reader.Record.roundtrip` proves that rebuilding a packed record from
its document and package byte lists gives the same record. The adapters
are tested against the old conversions and signed records. The tests
do not constitute a proof of the hex parsers.

### Inside one receive

Each build received the same 17 signed records in a fresh process.
The reader held **17,983,433 bytes** of packed documents and packages
at the end. Adding 17 commitments, indexes and ordinals brings the
[charge](POSTGRES.md#archive-budget) to 17,986,153 bytes. The process
also holds the runtime, checkpoint and endpoints. Its allocator can
keep released pages resident. Final RSS alone cannot tell how many
bytes the reader still needs.

The [untimed probe](model/bench_audit.py) adds samples to temporary
copies of the Lean sources. It checks that each insertion point occurs
exactly once. On Linux the [sampler](lean/postgres/MemoryProbe.lean)
reads service RSS and the high-water mark, then resets that process's
high-water mark with `/proc/self/clear_refs` mode 5. Each peak covers
the interval ending at the named boundary. Columns show the first
request's ending RSS and interval peak, then the highest interval peak
over all 17 requests, in MiB. These numbers include previously resident
pages. Adding them would count pages repeatedly.

<!-- table audit-phases -->
| Boundary | bounded first RSS | bounded first peak | bounded highest peak | Direct first RSS | Direct first peak | Direct highest peak |
| --- | --- | --- | --- | --- | --- | --- |
| start | 19.1 | 19.1 | 107 | 19.2 | 19.2 | 78.2 |
| request | 23.2 | 23.2 | 107 | 23.2 | 23.2 | 78.2 |
| decoded | 77.5 | 93.3 | 115 | - | - | - |
| packed | 77.5 | 77.5 | 115 | 25.2 | 25.2 | 78.2 |
| admitted | 77.5 | 77.5 | 115 | 25.3 | 25.3 | 78.2 |
| verified | 77.5 | 77.5 | 115 | 50.3 | 57.3 | 79.2 |
| update | 77.5 | 77.5 | 115 | 50.3 | 50.3 | 79.2 |
| encoded | 73.6 | 116 | 138 | 52.9 | 52.9 | 79.2 |
| insert | 79.6 | 79.6 | 107 | 60.9 | 60.9 | 79.2 |
| readback | 79.7 | 79.7 | 107 | 61.0 | 61.0 | 79.2 |
| commit | 79.7 | 79.7 | 107 | 61.0 | 61.0 | 79.2 |
<!-- end -->

- `start` precedes reading the line. `request` includes reading,
  splitting and checking the command. On the first request, decoding
  into lists reached 93.3 MiB at `decoded`. Direct decoding and packing
  finished together at `packed` with 25.2 MiB.
- `admitted` follows reader admission. `verified` follows the reference
  reader's decision, including signature verification and hashing.
  On the first direct request this interval peaked at 57.3 MiB. The
  verifier still uses a temporary byte list for one document. Later
  requests can reuse these pages.
- `update` follows the budget check and reader head update.
  `encoded` ends when the record parameters are ready for libpq.
  On the first request this interval reached 116 MiB with the bounded loader and
  52.9 MiB with direct encoding. Across the audit it reached 138 MiB
  with the bounded loader. The direct path stayed below 80 MiB throughout the probe.
- `insert` includes the round trip and receipt of the returned text.
  `readback` includes decoding and checking that row. `commit` covers
  the remaining checks, commit and preparation of the reply.
  The [raw traces](bench/postgres/audits/phases.json) also record
  separate backend RSS and cumulative peak after each request.

### Matched archive audits

The [driver](model/bench_archives.py) repeats the
[matched schedule](#matched-measurements) without probes. Each case
uses one disposable publisher and an offline verifier. Both services
audit the same document and package bytes under different archive IDs.
The baseline goes first. The driver checks the whole checkpoint reply.

All memory is in MiB. Audit columns give final RSS and high-water
mark in one fresh process per build. Reopen peaks are the highest
through the archive switch in three other fresh processes. The last
column is median service RSS after switching back to compact.

On 32-byte documents, the service audit peak rose by 0.2 MiB on
`0x01` and fell by about 3 MiB on `0x11` and `0x22`. All service
reopen peaks stayed within 1 MiB of the bounded loader. The main memory saving is
for large documents. The measured baseline service hash matches the
one recorded in the earlier [loader comparison](#large-archive-documents).

<!-- table audit-memory -->
| Profile | Records | Build | Service audit RSS / peak | Service reopen peak | Backend audit RSS / peak | Backend reopen peak | Service RSS back on compact |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0x01 | 1024 | bounded | 37.2 / 37.2 | 35.9 | 43.3 / 43.3 | 40.8 | 31.6 |
| 0x01 | 1024 | direct | 37.4 / 37.4 | 35.9 | 43.6 / 43.6 | 40.7 | 31.6 |
| 0x11 | 4096 | bounded | 114 / 114 | 119 | 115 / 115 | 123 | 51.6 |
| 0x11 | 4096 | direct | 111 / 111 | 119 | 113 / 113 | 115 | 50.9 |
| 0x22 | 2048 | bounded | 89.2 / 89.2 | 90.5 | 94.5 / 94.5 | 94.9 | 38.1 |
| 0x22 | 2048 | direct | 86.2 / 86.2 | 90.7 | 92.4 / 92.4 | 94.8 | 38.2 |
| 0x01 (1 MiB) | 17 | bounded | 95.9 / 137 | 76.5 | 28.6 / 38.4 | 34.2 | 60.6 |
| 0x01 (1 MiB) | 17 | direct | 79.4 / 79.4 | 76.5 | 28.5 / 38.4 | 34.2 | 60.6 |
<!-- end -->

Audit times are **bounded / direct** in seconds, one complete run per
build including reader creation, all receives and the final checkpoint.
Wall time includes scheduling delays. These runs give no estimate of
variation between audits. On `0x22`, service CPU fell from 44.4 to
40.2 seconds while wall time rose from 62.2 to 70.6 seconds. Use
the measured memory saving for sizing and check latency on the
intended host.

<!-- table audit-clocks -->
| Profile | Service CPU | Backend CPU | Wall |
| --- | --- | --- | --- |
| 0x01 | 7.97 / 7.44 | 1.04 / 1.16 | 18.5 / 16.6 |
| 0x11 | 56.4 / 51.1 | 5.02 / 5.12 | 113 / 95.5 |
| 0x22 | 44.4 / 40.2 | 2.96 / 3.05 | 62.2 / 70.6 |
| 0x01 (1 MiB) | 3.16 / 1.58 | 0.18 / 0.18 | 3.68 / 2.10 |
<!-- end -->

Switch times are **bounded / direct** in milliseconds. All three pairs
contribute to the median raw wall and both CPU columns. Adjusted elapsed
subtracts runnable delay and keeps only pairs where both samples meet
the [1% uncertainty rule](#what-the-driver-counts). **16 of 24 pairs
qualified.** None qualified on the return to compact for the 32-byte
`0x01` case, so its adjusted time is omitted. Runnable delays on the
shared host can also dominate raw wall time for short switches.

<!-- table audit-switches -->
| Profile | Switch to | Service CPU | Backend CPU | Pairs kept | Adjusted elapsed | Raw wall |
| --- | --- | --- | --- | --- | --- | --- |
| 0x01 | archive | 6,190 / 6,274 | 22.8 / 22.5 | 1 | 6,134 / 6,215 | 7,648 / 11,062 |
| 0x01 | compact | 10.5 / 10.2 | 1.39 / 0.78 | 0 | - | 72.5 / 22.8 |
| 0x11 | archive | 43,311 / 43,225 | 172 / 178 | 3 | 43,468 / 43,472 | 43,510 / 43,949 |
| 0x11 | compact | 28.5 / 24.5 | 0.95 / 0.87 | 2 | 28.0 / 26.2 | 29.5 / 25.5 |
| 0x22 | archive | 34,377 / 34,900 | 116 / 103 | 3 | 34,484 / 35,008 | 34,520 / 35,079 |
| 0x22 | compact | 27.8 / 28.1 | 0.82 / 0.70 | 3 | 28.9 / 28.9 | 28.9 / 28.9 |
| 0x01 (1 MiB) | archive | 924 / 926 | 57.0 / 58.2 | 1 | 984 / 1,003 | 991 / 1,012 |
| 0x01 (1 MiB) | compact | 56.0 / 55.6 | 3.37 / 3.14 | 3 | 59.0 / 58.4 | 59.5 / 58.7 |
<!-- end -->

### Repeat the audit comparison

The measured revision (`9f5e218`)
and [raw samples](bench/postgres/audits) include the driver, build
details, source revisions, executable hashes, host, CPU assignments
and PostgreSQL settings. In these files `baseline` means bounded and
`packed` means the direct conversions. The runs used Lean 4.15.0,
libpq 18.7, PostgreSQL 17.12 with flushed commits and ext4. The
four cases ran concurrently on separate efficiency cores, with
other work on the same host.

Use Linux with at least three physical cores, the [service dependencies](POSTGRES.md)
and the bounded loader sources. Start with a clean committed tree.
The first target runs the four long cases sequentially and then
the separate probe. The second checks the recorded files offline.

```sh
make -C security bench-postgres-audits
make -C security bench-postgres-check
```

To reproduce the recorded layout on this host, add `--from-78` to
the [four concurrent commands](#repeat-the-archive-comparison).
Run the following separately for the diagnostic build.

```sh
taskset -c 0,1,2,3 python3 -B security/model/bench_archives.py large-0x01 --from-78 --phases --cpu 0 --pg-cpu 1
```

To refresh the tables, copy the five completed `NAME.FILESYSTEM.json`
files from `security/.build/bench/postgres/audits` to
`security/bench/postgres/audits/NAME.json`, run
`make -C security bench-postgres-report` and review the conclusions.

`make -C security postgres postgres-recovery` passed all four service
tests and nine serial recovery tests on PostgreSQL 17.12. The checks
cover all two-character ASCII inputs to the hex decoder, canonical
encoding of all 256 byte values, the wire sentinels, malformed inputs,
exact and one-byte-over budgets, unchanged rows after refusal,
conflict evidence and reader switches. The
[large write test](RECOVERY.md#interrupted-archive-write) verified
both outcomes of a lost reply, the recovered checkpoints and a fresh
signature offline. The 13 parallel recovery tests and 10 client tests
passed. `make -C security lean crypto` passed, including the existing
proofs of framing, packed byte round trips and equality.

## Database space

All figures are bytes. Empty includes the installed schema. New root
includes the first root and its branch. The first signature adds any
child certificates. The final column measures write-ahead log generation,
separate from database size. Later signatures update existing state and
can replace certificates. They leave no signature log in the database.

For example, the 6,160 later signatures on `0x22` added 80 KiB to the database files altogether.
The average of 13.3 bytes is a change over this run, including space
allocated in pages. It does not predict a permanent charge per signature.

<!-- table database -->
| Profile | Empty | New root | After first | Certificate payload | End | Per later signature | WAL per later signature |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0x01 | 8156851 | 8189619 | 8189619 | 0 | 8189619 | 0.0 | 306 |
| 0x11 | 8156851 | 8189619 | 8238771 | 9356 | 8304307 | 21.22 | 467 |
| 0x22 | 8156851 | 8189619 | 8246963 | 18976 | 8328883 | 13.3 | 420 |
<!-- end -->

Publication starts with a new root. Each audit starts with an empty
reader in the same database, after the previous phase. Per record is
the change in allocated bytes divided by records processed. In particular,
the compact reader keeps only the latest record even when its table
grows. A deleted row can leave space for reuse. An archive can reuse space
that compact work freed, too.

<!-- table allocation -->
| Profile | Operation | Rows | Start | End | Per record | WAL per record |
| --- | --- | --- | --- | --- | --- | --- |
| 0x01 | publish | 1024 | 8189619 | 19338931 | 10,888 | 11,285 |
| 0x01 | compact | 1024 | 19355315 | 29341363 | 9,752 | 11,556 |
| 0x01 | archive | 1024 | 29341363 | 31315635 | 1,928 | 10,858 |
| 0x11 | publish | 4096 | 8189619 | 94975667 | 21,188 | 21,553 |
| 0x11 | compact | 4096 | 95016627 | 129423027 | 8,400 | 22,023 |
| 0x11 | archive | 4096 | 129423027 | 181450419 | 12,702 | 21,109 |
| 0x22 | publish | 2048 | 8189619 | 71530163 | 30,928 | 32,033 |
| 0x22 | compact | 2048 | 71571123 | 99817139 | 13,792 | 32,867 |
| 0x22 | archive | 2048 | 99817139 | 135534259 | 17,440 | 31,729 |
<!-- end -->

`pg_database_size` measures the database files including indexes, large
values and free space. Each raw snapshot includes `pg_total_relation_size`
by table and sequence. WAL figures use differences in
`pg_current_wal_insert_lsn()` across each phase on the private cluster,
including background activity. These are bytes generated. How much WAL
stays on the drive depends on checkpoints and retention. The service's
separate seed and mark directory is outside the database.

## How to reproduce it

Use the [service build dependencies](POSTGRES.md) on Linux, with at
least three CPUs available. Leave room for an ephemeral database in
`security/.build`. Long runs are opt-in.

```sh
make -C security bench-postgres
python3 -B security/model/bench_postgres.py sign-0x11 --cpu 2 --pg-cpu 3
```

The first command builds both executables and runs all six cases. The
second runs just one after the build. Use `--store DIR` to put both
database and signer files on a specific filesystem, and `--drive TEXT`
to identify the drive if sysfs cannot. The driver's socket timeout is
600 seconds by default. Raise it with `--timeout SECONDS` if verifying
an entire archive takes longer. This leaves the service's own socket
deadlines unchanged. The recording used 120 seconds. The default output is
`security/.build/bench/postgres/results`. A failed run writes a
`.partial.json` file. To publish a new set, run all six on a clean
commit with one build and one store configuration, replace the six
[case files](bench/postgres/cases), then run
`make -C security bench-postgres-report`. Review the prose against the
new measurements. `make -C security bench-postgres-check` checks the
recorded data, summary and tables without starting PostgreSQL. It also
runs as part of `make -C security bench-check`. The report and check
commands process the two batches separately.

### What the driver counts

- The [driver](model/bench_postgres.py) starts a fresh primary per case
  using the [process tests' harness](model/test_postgres.py), private
  Unix sockets, one operating system account and the signer role.
  Only `cylorService` creates the keys and changes application data.
  A separate administrative connection samples storage between requests.
- Each client sends one request at a time. A plain signature covers a
  five-byte context and a 32-byte document. The driver clocks process
  startup through `listening` and each measured request through its
  complete reply, including client framing and reading the clocks.
- The [reference method](BENCHMARK.md#how-it-was-measured) records raw
  wall time (`_ms`), user plus system CPU (`_cpu_ms`), runnable delay
  (`_wait_ms`) and uncertainty (`_doubt_ms`, by zero-based index,
  absent entries are zero). CPU counts the service alone, or the
  offline verifier for its checks. For client requests the persistent
  backend has its own `_backend_cpu_ms` and `_backend_wait_ms`.
  The latter is included in wait along with the service's and driver's
  delays. Startup and supervisor recovery include database work in wall
  time only. Database background processes and the driver contribute
  no CPU to the reported CPU columns.
- Elapsed subtracts runnable delay from wall. The residual called
  `blocked` subtracts service CPU from elapsed and includes database
  work, socket I/O and durable writes. It cannot isolate drive latency.
  The driver charges possible overlap of waits, all driver delay during
  socket requests, awake clock reads and CPU beyond the available
  span to uncertainty. Statistics drop samples above 1% of wall time.
  A dash means no eligible figure. p95 needs 100 retained samples and
  p99 needs 500. The raw files keep every sample.
- At milestones the driver reads Linux `VmRSS` and `VmHWM` for the
  service, its backend, the primary and the background processes visible
  in `pg_stat_activity`. A worker that comes and goes between samples
  can escape observation.
- `cylorRef offline` verifies **every** detached signature and inspects
  **every** package. The driver checks the returned ordinal and both
  commitments against the Python model, checks every stored package and
  skip entry, and samples signatures with the independent Python
  verifier. It requires the last publication retry to match exactly,
  both full checkpoints to match after switching readers, and both
  offline comparators to agree across every gap. It also checks that
  omitting a needed bridge reports a gap and requiring complete coverage
  refuses the bridge.

### Recorded runs

One Intel Core Ultra 7 265K, 61 GiB RAM, Ubuntu 26.04.1, Linux
7.0.0-48-generic, Lean 4.15.0 release, OpenSSL 3.5.5 and libpq 18.7.
The database and signer directory were on ext4 over LVM and dm-crypt on
the same CT1000P310SSD8 NVMe drive as the test store. PostgreSQL 17.12
used 128 MiB shared buffers, `fsync`, `full_page_writes` and
`synchronous_commit` on, and `wal_sync_method = fdatasync`. Every case
includes the server settings, build and binary hashes, CPU placement
and load. Flushing to stable storage remains an assumption about the
machine.

We ran each case twice because of contention. We kept one complete
run per case, choosing the one with more usable steady signatures or
more usable audit steps across both modes. That was the first run for
the `0x11` history and the second for the other five cases. All used
the same driver (`4c85c5e`).
Across the six recorded cases the offline
verifier checked 10,286 detached signatures and 7,168 history packages.

The service and offline verifier each ran on a performance core, the
cluster on an efficiency core, and the driver on other efficiency cores.
Cases used independent primaries. Some ran concurrently and there was
other work on the machine. The file cache was warm. Removing scheduler
delay leaves drive contention, cache effects and clock speed changes
in the figures. Omitted samples can also concentrate at busy times.
About a third of steady signatures failed the cutoff. The figures
describe the remaining samples, including their tails. Use the raw
wall times and omission counts when comparing these runs.
We stopped after two runs per case. Both reader modes completed and
the retained samples cover gaps through 4,094. Repeating until each
missing timing passes would favour quieter periods. For a whole audit
time, run the driver on the intended host under its expected load.

<!-- table runs -->
| Case | Start UTC | Minutes | Service core | PG core | Load | Verified |
| --- | --- | --- | --- | --- | --- | --- |
| history-0x01 | 2026-12-13 09:36:34 | 3.13 | 0 | 11 | 24.77 | 1024 |
| history-0x11 | 2026-12-13 09:14:00 | 12.4 | 0 | 17 | 8.74 | 4096 |
| history-0x22 | 2026-12-13 09:29:05 | 9.46 | 4 | 17 | 25.28 | 2048 |
| sign-0x01 | 2026-12-13 09:31:08 | 1.17 | 0 | 11 | 24.04 | 1028 |
| sign-0x11 | 2026-12-13 09:32:37 | 3.95 | 0 | 11 | 24.14 | 3093 |
| sign-0x22 | 2026-12-13 09:29:07 | 9.80 | 1 | 15 | 25.28 | 6165 |
<!-- end -->

## Service sizing runs

The [additional cases](bench/postgres/sizing/cases) use the same
durable paths and disposable keys for `0x12`, `0x21` and `0x23`.
Each signing run covers three bottom rollovers and 16 more positions,
then restarts on two fresh keys. Each history publishes 2,048 records,
checks every package, runs both full audits, switches readers and
tests bridges. Use the [original summary](bench/postgres/summary.json)
for `0x01`, `0x11` and `0x22` and the
[second summary](bench/postgres/sizing/summary.json) for the others.
Both retain the measured microseconds in the elapsed maxima.

The second build (`5ea80da`)
used the same machine, drive, toolchain, libpq and PostgreSQL version and
settings as the original runs. The binaries differ. Slot construction
then supported [other schedules](BENCHMARK.md#shortening-pauses).
Both sizing runs used the serial schedule. The client timeout rose from
120 to 600 seconds. We ran the six cases once each with overlapping
execution on distinct core pairs. The shell ran the five background
jobs at lower priority. Load and runnable delay varied considerably.
Neither batch isolates the effect of the profile from drive contention,
build changes or the timing of checkpoints and vacuum.

<!-- table sizing-runs -->
| Case | Start UTC | Minutes | Service core | PG core | Load | Verified |
| --- | --- | --- | --- | --- | --- | --- |
| history-0x12 | 2026-12-13 10:41:34 | 15.4 | 5 | 15 | 6.90 | 2048 |
| history-0x21 | 2026-12-13 10:41:34 | 17.7 | 6 | 16 | 6.90 | 2048 |
| history-0x23 | 2026-12-13 10:41:34 | 26.9 | 4 | 14 | 6.90 | 2048 |
| sign-0x12 | 2026-12-13 10:41:34 | 19.7 | 2 | 12 | 6.90 | 6165 |
| sign-0x21 | 2026-12-13 10:41:34 | 9.71 | 3 | 13 | 6.90 | 3093 |
| sign-0x23 | 2026-12-13 10:41:19 | 26.2 | 1 | 11 | 6.03 | 12309 |
<!-- end -->

The offline verifier checked 21,567 detached signatures and 6,144
packages in this batch. Here are plain signing peaks, median elapsed
and wall time for the same kept steady signatures, the longest complete
restart through reply and mean file growth and WAL generation per
publication. Times here are rounded for display. The calculator applies
limits before display rounding.

<!-- table sizing -->
| Profile | Service KiB | Backend KiB | Elapsed ms | Wall ms | Max restart s | DB B/publication | WAL B/publication |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0x12 | 22204 | 27736 | 23.2 | 48.8 | 22.455 | 21,244 | 21,808 |
| 0x21 | 22492 | 27036 | 22.4 | 46.0 | 11.194 | 30,984 | 32,031 |
| 0x23 | 25368 | 31388 | 27.7 | 41.3 | 44.138 | 31,236 | 33,132 |
<!-- end -->

On `0x12` and `0x21` runnable delay accounted for nearly half the
wall time across kept steady signatures. On `0x23` the share was 32%.
For a deadline, repeat on the intended host and check wall times.

### Timing coverage across both batches

Cells give **kept / attempted** after the 1% uncertainty cutoff.
Create includes the history root. Restart requires all three steps
on one key. Steady and publish exclude first use, block switches and
rollovers. Exclusions affect the timings alone. All snapshots count
toward process peaks and file growth. Each summary also gives omitted
counts by operation and gap, including the history pauses and switches.

<!-- table coverage -->
| Profile | Create | First | Steady | Restart | Bottom | Publish | Compact | Archive |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0x01 | 4/4 | 2/3 | 672/1023 | 2/2 | - | 347/1023 | 790/1024 | 827/1024 |
| 0x11 | 4/4 | 3/3 | 2084/3085 | 2/2 | 3/3 | 2924/4092 | 2947/4096 | 2751/4096 |
| 0x12 | 4/4 | 3/3 | 4926/6154 | 2/2 | 3/3 | 1572/2046 | 1734/2048 | 1753/2048 |
| 0x21 | 4/4 | 3/3 | 2532/3085 | 2/2 | 3/3 | 1541/2046 | 1823/2048 | 1728/2048 |
| 0x22 | 4/4 | 3/3 | 4145/6154 | 2/2 | 3/3 | 989/2046 | 1638/2048 | 1938/2048 |
| 0x23 | 4/4 | 3/3 | 10150/12292 | 2/2 | 3/3 | 1557/2046 | 1687/2048 | 1557/2048 |
<!-- end -->

### Repeat the second batch

With the [build dependencies](POSTGRES.md), run
`make -C security bench-postgres-sizing` from a clean checkout on Linux
to build and run these six cases in sequence. For the recorded core
placement we used the following commands on a 20-core host.

```sh
make -C security bench-postgres-build
python3 -B -u security/model/bench_postgres.py sign-0x23 --cpu 1 --pg-cpu 11 &
python3 -B -u security/model/bench_postgres.py sign-0x12 --cpu 2 --pg-cpu 12 &
python3 -B -u security/model/bench_postgres.py sign-0x21 --cpu 3 --pg-cpu 13 &
python3 -B -u security/model/bench_postgres.py history-0x23 --cpu 4 --pg-cpu 14 &
python3 -B -u security/model/bench_postgres.py history-0x12 --cpu 5 --pg-cpu 15 &
python3 -B -u security/model/bench_postgres.py history-0x21 --cpu 6 --pg-cpu 16 &
wait
```

The first command after the build ran in a separate foreground shell
in the recording. Expect six complete JSON files under
`security/.build/bench/postgres/results`. To refresh this batch, copy
those six files into `security/bench/postgres/sizing/cases` and run
`make -C security bench-postgres-report`. The report and calculator
require matching machine, toolchain, workload and storage settings
across the batches. Commits and binary hashes can differ between them.
Refresh both batches when changing hosts. Review the examples and
observations when replacing measurements. No benchmark runs in the
following check.

```sh
make -C security bench-postgres-check sizing-check
```

Expect `PostgreSQL summary and tables match the cases` and both test
suites to print `OK`.

## Unmeasured costs

<!-- table skipped -->
| Skipped | Reason |
| --- | --- |
| Bottom rollover on 0x01 | One slot. The next request returns exhausted. |
| Higher rollovers and exhaustion of deeper profiles | Gapless runs cover three bottom rollovers. Even 0x21 needs 1,048,576 signatures before its first upper rollover. |
| Other profiles and histories beyond the recorded lengths | The two batches cover all six recommended defaults and histories of 1,024 to 4,096 records. |
| Long runs in CI | They take minutes per case and depend on the host and drive. |
<!-- end -->

<!-- table unmeasured -->
| No measurement | For sizing |
| --- | --- |
| Other processors, drives, databases and concurrent client workloads | Repeat on the intended host. The timings are for one client per root. |
| Background CPU, transient connections at startup and uniquely resident database memory | Elapsed includes server work. Individual process peaks can share pages. |
| Reopening a compact reader in isolation | Full audits keep a reader open. Use the switch timing only when replacing an archive. |
| Long-run space after vacuum, retention of WAL and backups, and storage for other document sizes | Use the measured file deltas for these runs only. Provision for churn separately. |
| Cold caches, replication and failover | No estimate. |
<!-- end -->
