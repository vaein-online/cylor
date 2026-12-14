# Size one Cylor v3 root

Run the [calculator](model/size_profiles.py) from the checkout root with
Python 3.10 or newer. The default uses the [Linux test store](bench/summary.json).
Use [`--service` for cylorService on PostgreSQL 17](#size-the-postgresql-service).
Both read checked-in measurements. No build, keys, network or third-party
modules are needed.

```sh
python3 -B security/model/size_profiles.py --per-day 100 --years 10 --margin-percent 25
```

**Expected default `0x11`** (decimal `17` for [`cylorRef`](REFERENCE.md#line-protocol)).
It signs at depth 2 with 1,024 positions per slot. The 265-byte key covers
1,048,576 positions. Budget 365,000 signatures, 91,250 extra and 1,024 for
one lost child. That leaves **591,302 spare**. At this rate the root lasts
10,485 full days nominally or 8,380 with both allowances.

The next default, `0x12`, sends 18,649 bytes per signature against 18,517
for `0x11`. It doubles the interval between pauses to 2,048 positions and
roughly doubles the observed pause to 11 seconds. At the same capacity
as `0x11`, the single slot of `0x0b` sends only 9,801 bytes and never rolls
over, but took over 90 minutes to set up and peaked at 318,196 KiB.

## Read the result

- **Fits** means capacity and every requested limit passed. The
  [published rule](DEFAULTS.md#size-the-root) takes the smallest detached
  signature among the six eligible defaults. The other benchmarked profiles
  appear separately in order of signature size. An unbenchmarked profile
  can still meet a purely arithmetic requirement.
- **Untested** means a required measurement is missing (`?`). A known
  failure makes the profile **rejected** even if another cost is unknown.
  With no eligible default the command shows an example of another fit,
  preferring a benchmarked one. With no fit it distinguishes missing
  evidence from rejection of all 256.
- Repeat `--profile 0x11 --profile 18` to inspect particular bytes in hex
  or decimal. Use `--all` for all 256 in byte order. These change only the
  detail lines. A completed calculation exits 0 even when nothing fits.
  Invalid arguments exit 2.

## Size the PostgreSQL service

Try the same workload and cap against both stores.

```sh
python3 -B security/model/size_profiles.py --per-day 100 --years 10 --max-memory-kib 19000
python3 -B security/model/size_profiles.py --service --per-day 100 --years 10 --max-memory-kib 19000 --profile 0x11
```

The test store recommends `0x11` at **18,904 KiB**. The service reports
**no confirmed fit**. On `0x11` the service alone peaked at **21,464 KiB**.
Its PostgreSQL session reached **26,800 KiB** in a separate process.
The service measurements predate [disclosure checkpoints](BENCHMARK.md#disclosure-checkpoints).
The test-store series includes them. Measure the current service on
the intended host before relying on a tight cap.

For a longer-lived root, hold the service budget at 23,000 KiB and
change only the session cap by one KiB.

```sh
python3 -B security/model/size_profiles.py --service --per-day 250 --years 30 --max-memory-kib 23000 --max-backend-kib 27736
python3 -B security/model/size_profiles.py --service --per-day 250 --years 30 --max-memory-kib 23000 --max-backend-kib 27735
```

The first recommends **`0x12`** at 22,204 KiB for the service and
27,736 KiB for the backend. The second recommends **`0x21`** at
22,492 and 27,036 KiB. That saves 700 KiB on the backend and costs
9,224 more bytes per detached signature.

Both caps include equality and cover **plain signing**, including the
long run and restarts. Each applies to the largest sampled resident
high-water mark of that process. See the detail
lines for the primary, checkpointer, writers and launchers. PostgreSQL
maps shared pages into multiple processes and their peaks occur at
different times. Adding those numbers would double-count pages and
combine loads the host may never see together.

### Time to the next signature

```sh
python3 -B security/model/size_profiles.py --service --per-day 100 --years 10 --max-setup-ms 5660 --max-restart-ms 10990 --max-rollover-ms 5564
python3 -B security/model/size_profiles.py --service --per-day 10000 --years 10 --max-rollover-ms 100000 --profile 0x21
```

The first recommends `0x11`. All three time caps are tight. Setup ends
when the new service is listening. The first signature costs up to
5,587 ms more in these runs. Ordinary signing took a **median 22.235 ms**,
excluding first use, block switches, rollovers and restarts. Restart
through the next reply took up to **10,990 ms**. PostgreSQL stays up.
For each key we add `serve`, `recover` and signing at ordinal one, keeping
only triples with three accepted timings on that key.

The second has **no confirmed fit**. Even a 100-second allowance cannot
establish an upper rollover time on `0x21`, `0x22` or `0x23`. The runs
reached three bottom rollovers on each. Service mode leaves upper pauses
unknown. It uses no test-store timings, fixtures or image sizes.

Except for the steady median, times use the largest accepted elapsed
sample for each event, including root creation before history publication.
Elapsed includes durable writes and subtracts measured runnable delay.
The [two batches](POSTGRES-BENCHMARK.md#service-sizing-runs) exclude
timings with uncertainty above 1% of wall time. The calculator reads
decimal seconds to six places and rounds **up** to whole milliseconds.
For example, 5,563.004 ms for a bottom rollover requires 5,564 ms.
These observations describe one client with warm caches. Allow headroom
for scheduling, queueing and the actual load.

### Database and history

For `0x11`, PostgreSQL used 8,156,851 B with the schema installed,
8,189,619 B with a new root and 8,238,771 B after the first signature
and its certificate. These are successive totals. Plain signing updates
state without saving each signature.

Publishing **4,096** records grew the database by **21,188 B per record**
on average and generated **21,552.58 B of WAL per record**. File growth
already includes stored packages, indexes and reusable space. Keep the
exact wire and archive totals separate. The write-ahead log (WAL) figure
measures bytes generated. Space retained depends on checkpoints and
retention policy. Budget separately for signer files, documents and backups.

The [history cases](POSTGRES-BENCHMARK.md#service-sizing-runs) start
empty and end at 1,024 records for `0x01`, 4,096 for `0x11` and 2,048 for
each other default. They use 32-byte documents. The calculator reports
the observed averages over those runs, without extrapolating database
or reader memory to the full workload. A compact reader retains the
latest record. An archive reader retains every document and package and
checks them again on reopen. In the original `0x11` run the service peak was 22,900 KiB
through the compact audit and 2,145,592 KiB through archive reopen.
These runs publish first, then audit in compact and archive order.
Freed database pages can be reused across phases. For deployments that
also publish or read, check those separate peaks before choosing a host.

The calculator labels these cumulative peaks as historical. For current
archive memory see the [paired audits and reopens](POSTGRES-BENCHMARK.md#auditing-large-documents)
on `0x01`, `0x11` and `0x22`. They isolate reopen in fresh processes,
so substituting those peaks into the old cumulative series would mix
different workloads. Reader peaks do not enter the signer limits.

The [archive budget](POSTGRES.md#archive-budget) was introduced after
both batches. For a consecutive archive with no conflicts the service
charges the document and package plus 160 B per record. The largest
measured archive would use 77,090,816 B of the 128 MiB default. This
admission charge differs from the package and skip-entry totals above
and from the service's resident memory. The recordings exclude the
new budget check and the separate [four-way tree experiment](POSTGRES-BENCHMARK.md#four-way-tree-builds-on-the-service).

## Try the test-store boundaries

```sh
python3 -B security/model/size_profiles.py --per-day 1 --days 819
python3 -B security/model/size_profiles.py --per-day 1 --days 820
```

With the default 25% margin, 819 signatures need exactly 1,024 positions.
One more needs 1,025, moving the default from `0x01` to `0x11`.

```sh
python3 -B security/model/size_profiles.py --per-day 250 --years 30
python3 -B security/model/size_profiles.py --per-day 250 --years 30 --max-setup-ms 6000
python3 -B security/model/size_profiles.py --per-day 250 --years 30 --max-rollover-ms 6000 --profile 0x21
```

The first gives `0x12`. Capping **setup** at six seconds changes the
recommendation to `0x21` (5,729 ms against 11,076 ms). The extra level
costs 9,224 bytes per signature. Capping **rollovers** alone at six seconds
leaves no confirmed default. The `0x21` bottom pause fits at 5,620 ms.
The upper pause every 1,048,576 positions took 16,430 ms in a
[fixture](BENCHMARK.md#the-fixture) that jumped ahead on a disposable key.
Its uninterrupted time remains untested.

```sh
python3 -B security/model/size_profiles.py --per-day 100 --years 10 --max-memory-kib 18903
python3 -B security/model/size_profiles.py --per-day 100 --years 10 --max-signature-bytes 10000 --max-setup-ms 60000
```

The first is one KiB below the peak for `0x11`. No measured signer fits.
In the second, 251 profiles fail and five lack setup measurements.
Measure those candidates or revise a limit before choosing.

## Count positions and bytes

Give positive whole signatures per day and either whole days or years
(365 days each). Sum all new plain signatures and publications across
applications sharing the root, e.g. 60 plus 40 per day. Signing the same
bytes again spends a position. Sending a stored result or retrieving an
exact committed retry spends none.

For demand `N` and nonnegative integer margin `m`, reserve
`N + ceil(N × m / 100)`, plus one root child at depth above one.
For width `b` and depth `d`, that child represents `b^(d−1)` positions.
Subtract the total from `b^d` for spare capacity. Budgeted lifetime takes
the largest whole number of days that still fits this rule. An interrupted
bottom reservation burns one position. A parent reservation lost before
activation can lose an entire subtree. Increase the margin for bursts or
repeated losses and [plan a successor](DEFAULTS.md#size-the-root) early.

The [v3 sizes](../docs/cylor-xmss-spec.md#7-capacity-cost-and-the-2048-example)
are exact. The estimated plain signer image includes the key and active
certificates after the first signature in the Linux test store. Saving
every detached signature costs another `N × signature bytes`.

For [revision 2](../docs/cylor-xmss-history.md#costs-and-assurance) each package
already contains the signature and adds 112 bytes. A bridge costs `64 + 4d`
bytes per skipped record. The two archive totals assume all `N` are history
records, with one package and one skip entry each. For a mixed workload,
multiply each unit by its actual count. Add documents, seed, database
overhead and backups separately. Compare the [test store](BENCHMARK.md#histories)
and [PostgreSQL database growth](POSTGRES-BENCHMARK.md#database-space).

## Interpret the limits

All caps are inclusive, in nonnegative whole units. Without `--service`
the filters use **observed maxima** for plain signing in the
[test-store benchmark](BENCHMARK.md#how-it-was-measured).
It ran native Lean 4.15.0 on one Intel Core Ultra 7 265K performance core,
32-byte documents, 5-byte context, warm file cache, Linux test store
(ext4, tmpfs for `0x20`, both for `0x01`). Elapsed times include storage
waits and exclude scheduling delay. The calculator takes the largest
observed time across stores for each event and rounds it **up** to whole
milliseconds before comparing it. For example, 5,593.492 ms
for setup on `0x11` needs a limit of at least 5,594 ms. The
[defaults guide](DEFAULTS.md) reports mostly CPU medians.

The summary's `sizing_peaks` includes every timed root creation that
passed the benchmark's uncertainty check, even before a fixture jump,
publication or payload test. Signer peaks include restarts and fixture
processes on standard documents. First signatures are at position zero.
The [parallel tree experiments](BENCHMARK.md#shortening-pauses) use a
different schedule and wall clock and stay separate.

| Option | What the calculator checks |
| --- | --- |
| `--max-signature-bytes` | Ordinary detached signature, before any history framing or compact transport |
| `--max-key-bytes` | Root public key |
| `--max-memory-kib` | Test signer or service process peak resident set in 1,024-byte units |
| `--max-backend-kib` | PostgreSQL session peak resident set in KiB (`--service` only) |
| `--max-setup-ms` | Root generation alone, with first signing time shown separately |
| `--max-restart-ms` | Service startup through recovery and next signing reply (`--service` only) |
| `--max-rollover-ms` | Every normal rollover level over the root's life, excluding restarts, block switches and fixture jumps |

At each positive multiple of `b^k` below capacity, the lowest `k` slots
roll together. Read the deepest applicable timing at that position.
At depth one there is no rollover (`-`). Skips change when pauses occur.

These samples cannot guarantee throughput or deadlines. Check bursts,
restarts, payload and store on the intended hardware. These resource
estimates imply no security level.

## Reproduce the checks

```sh
make -C security sizing-check defaults-check
```

Expect both suites to print `OK`. The [sizing tests](model/test_size_profiles.py)
compare every byte with the independent v3 and history models and run the
CLI examples. On Linux, `make -C security bench-postgres-check` checks
both service summaries and tables against the raw cases without a running
server. [Repeating the measurements](POSTGRES-BENCHMARK.md#service-sizing-runs)
is opt-in. With the [build dependencies](REFERENCE.md#build-and-run),
`make -C security lean` also compares the models with Lean and
`make -C security bench-check` checks the summary against the raw cases.
