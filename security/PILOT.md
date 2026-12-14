# What did the two document readers verify?

Both readers recovered the **same head at count 3**. Only reader 1
verified all three signatures. Reader 2 verified records 0 and 2, and
connected them with the skip entry for 1. Its verified prefix stayed
**1**, even after recovery, a change of signing root and an offline audit.

| A checkpoint | Version | Count | Next ordinal | Verified prefix | Retained indexes | Gaps |
|---|---:|---:|---:|---:|---|---|
| Reader 1 | 3 | 3 | 4 | 3 | 0, 1, 2 | None |
| Reader 2 | 2 | 3 | 4 | 1 | 0, 2 | [1, 2) |

Neither reader adopted a head or recorded a conflict. Under the trustee's
new full key B, each started again from B's genesis and checked B's
record 0. **Research only.** This short trial covers the first batch of
the [deployment plan](DEPLOYMENT.md#workload-and-limits).

## Run from a clean checkout

Use Linux x86-64, Git, make, Lean 4.15.0 and [rootless
Podman](POSTGRES.md#separate-accounts) with delegated cgroup v2 CPU,
memory, swap controls and memory pressure counters. Allow space for the
image layers and Lean build in addition to the trial budgets below.

```sh
make -C security pilot
```

The [launcher](test-postgres-accounts) pins the Debian image by digest
and the signed package archives at `20261213T000000Z`. The build needs
network access on a cold cache. The [container](lean/postgres/Containerfile)
builds the Lean verifier and instrumented service from the checkout.
Execution has no network, no swap or core dumps and no existing database
or keys. Each scenario provisions a fresh peer-authenticated primary and
two databases. The command checks both scenarios and removes the container
including its keys, journal, backup and exports. Podman keeps build layers.
Expect two passing tests and exit status zero. Keys and timings vary.

The [sanitized transcript](bench/postgres/pilot.txt) records the binary
hashes and output at `cb54f3e`
on reference `e16461d`.
The run used Podman 5.7.0, Debian PostgreSQL 17.12, Python 3.13.5 and
Lean 4.15.0 on a Core Ultra 7 265K. No seeds, tokens, signed bytes or
private paths are needed to compare outcomes.

## Trust inputs and checks

- The [application](client/pilot.py) uses [Python client v1](CLIENT.md).
  Pin v3 profile `0x11`, the entire 265-byte witnessed key, revision 2,
  application `pilot` and detached context `batch`, both ASCII. Documents
  are consecutive integers in 32-byte big-endian form. Save inputs before
  sending. Keep signed results, rows, skip entries, per-reader receipts
  and checkpoint summaries separately under each pin.
- The [harness](model/postgres_pilot.py) simulates trustee T and supervisor
  W. T's ordered register, the publisher and both reader pin books use
  the [succession rules](SUCCESSION.md). Each admission checks the full
  pin and retirement records. Creation uses a fresh disposable service
  identity and seed. W runs serial `checkService`, principal 1, archive
  readers 1 and 2 and `--archive-bytes 33554432` on every start.
- W receives the application's real Unix socket requests, checks each
  against the expected operation and passes it through a private pipe to
  a `cylor_client` worker. Only the harness uses SQL, the supervisor
  socket or test controls. The [witness](WITNESS.md) checks every
  expected row and signer mark and flushes the journal before releasing
  a reply. It traces actual XMSS calls, rejecting a repeated tree and
  leaf. The [Python model](model/history.py) independently verifies
  signatures, endpoints, ordinals, skips and comparisons. Two separate
  [SQLite readers](model/history_store.py) replay the deliveries and
  check the verdicts, retained records and coverage.

## What happened in both runs

1. The detached summary 0 used position `0/0`. Manifests 1–3 took
   `0/1`–`0/3` at logical indexes 0–2. A single parent signature
   installed the certificate. After publication 2 committed and W
   flushed END 13, W closed the publisher's connection without a reply.
   The client reported `uncertain` and possible change. Readers could
   still retrieve the committed row.
2. Reader 1 required full coverage throughout. Reader 2 linked 0 and
   required full coverage for the bridge to 2. It got `incomplete` and
   the identical checkpoint at count 1. With that requirement relaxed,
   it got `bridged`. This matches [reader rules 4 and 5](../docs/cylor-xmss-history.md#reader-rules).
   The commitment covers the skipped claim. It supplies no signature
   check for 1.
3. The DBA took a physical backup with streamed WAL. Between requests
   the harness stopped the primary immediately and killed the signer.
   After WAL replay on the original storage, [all four facts](DEPLOYMENT.md#operator-checklist)
   held at closed END 22, generation 0, version 16. Recovery advanced to
   generation 1, version 17. The old owner was refused. Both checkpoints
   matched every saved field before the publisher retried.
4. Reading 2 recovered the exact package and skip. Retrying document 3
   returned the same package byte for byte. Changing its last byte gave
   `conflict`. Neither request wrote state, reserved a position or made
   an XMSS call. A fresh detached probe for document 4 at `0/4` verified
   under A, bringing the total to six XMSS calls including the parent.

## Two routes to B

**Scheduled.** With three days left on a simulated clock, W prepared B
with a separate directory, sockets, database and journal while A remained
eligible. The publisher and readers refused the preview. W rechecked
A's last confirmed state, detached signatures, publisher results and both
readers' receipts before T vetoed A. B used documents 5 and 6 for a
summary and the first new manifest.

**Emergency.** The operator injected one more publication request for
document 5 at A's index 3 and killed the worker immediately after the
reservation committed. SQL was at version 19, the mark at 18. Position
`0/5` was spent without a signature or append. BEGIN 31 remained open.
The supervisor withheld `latest`, observed a stopped read and issued
no recovery command. T vetoed A before B existed. The pending input
stayed quarantined. B used documents 6 and 7.

**In each case** T's veto left no eligible key. Offering the real B
without T's cutover failed. Once T recorded the cutover, the publisher
and both readers confirmed the identical entry. Reverting to A was
refused. The harness checked both fresh checkpoints and B's distinct
genesis. B's summary spent `0/0` and its publication at **index 0**
used `0/1`. Both readers reached count and prefix 1.

After retiring B for cleanup, the harness checked that no signer was
running. It reopened the old receipts under A, verified both detached
signatures, inspected all three packages and compared each reader's
endpoints with its own evidence. Each record at index 0 authenticated
under its own key. Comparing them returned `inconclusive` under both
pins. Equal indexes need no bridge.

A's receipts retain their original assurance under the
[existing signer assumptions](ASSURANCE.md). The
emergency was a loss of freshness evidence with custody assumed intact.
Verification gives no trusted signing time or proof of a final head.
A possible seed disclosure would also put origin in doubt under the
[compromise policy](SUCCESSION.md#what-survives).

## Measured against the deployment plan

| Observation | Scheduled run | Emergency run | Target |
|---|---:|---:|---:|
| Longest timed request | 5.606 s | 5.729 s | 120 s |
| First batch including creation and enrolment | 13.533 s | 13.595 s | 600 s |
| Primary crash through next verified signature | 12.201 s | 12.191 s | 900 s |
| Replacement through B's two checkpoints | 6.675 s | 18.009 s | 86,400 s for emergency |
| Highest individual service RSS | 22,236 KiB | 22,304 KiB | 2 GiB |
| Reader 1 and 2 archive charges on A | 56,463 and 37,738 B | 56,463 and 37,738 B | 33,554,432 B each |
| Local state including 32,768 KiB of WAL | 72,588 KiB | 72,588 KiB | 4 GiB free initially |
| Journal, trust records and exports | 896 KiB | 900 KiB | Share 4 GiB external with backup |
| Physical backup | 55,540 KiB | 55,540 KiB | Same external budget |

The request bound includes the gate, journal, reader switches and client
verification. A subsequent request or the end of the application phase
bounds completion of the previous one. Recovery includes primary restart,
fencing, cold trees, both checkpoint checks, retries and verification.
Scheduled replacement starts at veto after preparation. Emergency timing
starts before the interrupted publication. Neither includes real travel
or human approval delays.

Both runs shared a four-CPU quota and 4 GiB RAM limit. A separate
fault check ran concurrently with part of the scheduled run on the
same host, outside the measured cgroup. Together the two pilot runs
used 84.306 CPU seconds in 84.383 seconds of tests. The cgroup peaked
at 240,361,472 bytes with zero reported memory pressure stall time.
The harness read each signer's Linux `VmHWM` before killing it. Disk
figures are sampled maxima of allocated blocks over 43 and 44 samples
respectively. They can miss transient peaks. Local state includes
the model readers. B charged 18,821 bytes per archive. The publication
conflict added no reader evidence.

**Storage qualification failed.** The host's shared disk had less than
4 GiB free and there was no independent 4 GiB evidence disk. The recorded
build and run used a fresh Podman store on tmpfs with an overlay filesystem.
Shared free space stayed above the 1 GiB stop threshold. Process kills
exercise WAL replay on that storage. They cannot establish persistence
after power loss, ext4 performance, independent custody or retention.
The existing assumptions about current W and T records, exclusive
execution, trustworthy storage and seed custody still apply.

**Untested at this scale.** The runs omit the remaining 299 batches per
root, hour spacing, rollover, growing archives and conflicts, whole-host
memory pressure and 30-day retention. Timings met the short trial's
targets. Establishing fit would require the full schedule on the
separately provisioned storage with host monitoring and retained evidence.
