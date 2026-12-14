# What the reference costs

How slot width and depth change the time, memory and storage that signing,
verifying and keeping a history take with [`cylorRef`](REFERENCE.md).
**Research figures from one machine. Every key here is disposable.**

For measurements on `cylorService`, including larger histories, see the
[PostgreSQL 17 benchmark](POSTGRES-BENCHMARK.md).

## Try it

```sh
make -C security bench-quick
```

About three minutes on a free core. It signs with fresh keys through
`cylorRef` and its [test store](LOCAL.md), compares 45 facts that must not
vary (byte counts, signing calls, addresses) with
[the recorded ones](bench/quick.json), and prints this machine's times
next to the recorded machine's:

```text
processor time, median                                  here  recorded  ratio
one disclosure link, isolated (us)                     3.538     3.480   1.02
one XMSS leaf, isolated (ms)                           5.310     5.311   1.00
one height-10 tree, isolated (s)                       5.457     5.461   1.00
root generation 0x00 (s)                               5.527     5.536   1.00
first signature 0x00 (s)                               5.449     5.623   0.97
first signature after a restart 0x00 (s)               5.655     5.460   1.04
steady signature 0x00 (ms)                             3.399     3.438   0.99
steady signature 0x00 with its store (ms)             11.818    19.478   0.61
offline verification 0x00 (ms)                         4.607     4.781   0.96
bottom rollover 0x11 (s)                               5.432     5.440   1.00
offline verification, last address of 0x10 (ms)       11.032    10.676   1.03
history publication, row 20 of 40 (ms)                17.460    18.802   0.93
full audit per record, compact (ms)                    4.178     4.077   1.02
bridge over 38 records (ms)                            4.975     4.791   1.04

facts: 45 of 45 equal to security/bench/quick.json
```

The facts decide the exit status. The times decide nothing.

## What it shows

For the optional four-core build and the two experiments see
[Shortening pauses](#shortening-pauses). The main series below uses the
default one-core publisher.

A profile byte sets a **depth** (levels of slots) and a **width** (positions
per slot). Four rules explain every table below.

1. **A tree costs its leaves.** A slot is one or more trees of height 10,
   16 or 20: as many as its width needs. Root generation builds the root slot. A process
   builds a slot again the first time it signs with it. The first signature
   of a new root needs every level. A restart later needs only the bottom
   slot, because the certificates above it are in the store.
2. **A disclosure takes at most 31 links per slot once cached.** Building
   a slot walks the entire chain once and saves every 32nd value. Signing
   at bottom position `j` now walks `(width − 1 − j) % 32` links. A new
   parent certificate does the same at its own digit. Verification still
   walks `digit + 1` links at every level and slows down late in a wide slot.
3. **Depth costs bytes, and time at the start.** Each level adds one
   certificate to the signature and to the signer's store, one XMSS
   verification, and one slot to the root's first signature. Every `width`
   signatures the bottom slot is replaced: a pause of one slot's trees at
   any depth.
4. **After the first, a signature leaves nothing behind.** The first
   signature writes one certificate for each level below the root. From then
   on the signer's store keeps its size for the life of the root. A history
   adds one package per record.

<!-- table units -->
| Unit | Median on this machine |
| --- | --- |
| One disclosure link | 3.48 us |
| One XMSS leaf | 5.31 ms |
| One whole tree | height 10: 5.52 s, height 16: 353 s, height 20: 5,667 s |
| One XMSS signature, one XMSS verification, height 10 | 2.58 ms, 3.06 ms |
| Signer process before its first signature | 16.1 MiB |
| Each level of the signer's path | 0.66 MiB |
| Each tree the signer has cached | height 10: 0.28 MiB, height 16: 18.4 MiB, height 20: 294 MiB |
| Off the processor for one signature: the store's write and sync, and the pipe | ext4: 12.5 ms, tmpfs: 0.04 ms |
<!-- end -->

Each profile got three fresh keys. Root generation and the first signature
are the median of the three. The run of signatures is the first key's. The
other two were closed after their first signature and opened again:
`Restart` is the next signature. `Steady` leaves out the first signature
and the [pauses](#pauses). Times are processor time on one core:
[how it was measured](#how-it-was-measured).

Two rows differ. `0x01` ran on ext4 and on tmpfs: root generation, first
signature, restart and last address pool both runs, six keys in all, and
the other columns are the ext4 run's. `0x20` is the long run: one key, no
restart, and one steady signature kept in every 251. The last address
names its source: `fixture` means a [jump](#the-fixture) took the store
there.

<!-- table profiles -->
| Profile | Depth x width | Capacity | Root generation (s) | First signature (s) | Restart (s) | Steady signature (ms): median / p95 / p99 | Steady samples | Verification (ms): early / late | Verification at the last address (ms), source | Signatures in the run |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `0x00` | 1 x 512 | 2^9 | 5.52 | 5.45 | 5.49 | 3.44 / 3.68 / 3.78 | 511 | 3.70 / 5.39 | 5.59, measured | 512 |
| `0x01` | 1 x 1,024 | 2^10 | 5.52 | 5.46 | 5.48 | 3.40 / 3.70 / 3.82 | 972 | 3.75 / 7.20 | 7.11, measured | 1,024 |
| `0x11` | 2 x 1,024 | 2^20 | 5.54 | 10.9 | 5.51 | 4.30 / 4.56 / 4.65 | 3,079 | 7.46 / 10.8 | 14.3, fixture | 3,089 |
| `0x12` | 2 x 2,048 | 2^22 | 11.0 | 21.9 | 11.0 | 4.36 / 4.66 / 4.76 | 5,918 | 7.68 / 14.4 | 21.3, fixture | 6,161 |
| `0x20` | 3 x 512 | 2^27 | 5.60 | 16.5 | - | 4.79 / 5.09 / 5.54 | 1,027 | 12.2 / 13.7 | - | 262,161 |
| `0x21` | 3 x 1,024 | 2^30 | 5.66 | 16.6 | 5.50 | 5.39 / 5.94 / 6.23 | 2,835 | 11.9 / 15.2 | 21.3, fixture | 3,089 |
| `0x22` | 3 x 2,048 | 2^33 | 11.1 | 32.9 | 11.0 | 5.34 / 5.78 / 5.97 | 5,879 | 11.4 / 18.3 | 32.1, fixture | 6,161 |
| `0x23` | 3 x 4,096 | 2^36 | 22.1 | 66.0 | 21.8 | 5.22 / 5.70 / 5.99 | 7,520 | 11.4 / 24.8 | 52.6, fixture | 8,209 |
| `0x30` | 4 x 512 | 2^36 | 5.50 | 22.0 | 5.47 | 5.95 / 6.59 / 6.84 | 1,549 | 15.1 / 16.9 | 22.0, fixture | 1,553 |
<!-- end -->

`0x00` and `0x01` are the control: one tree each, so they differ only in
the 512 positions `0x00` never uses.

## Equal capacity

The same number of signatures from a deep narrow root and from a shallow
wide one. The steady columns compare medians near each end of a slot.
For height 10 each end covers one sixteenth of the slot. For height 20
the two runs cover 32 positions each, excluding each process's first
signature from the medians.

<!-- table equal -->
| Profile | Depth x width | Capacity | Signature (bytes) | Signer store (bytes) | Root generation (s) | First signature of a process (s) | Steady signature, first to last positions (ms) | Verification at the last address, fixture (ms) | Bottom rollover (s) | Signer resident (MiB) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `0x11` | 2 x 1,024 | 2^20 | 18,517 | 9,774 | 5.54 | 10.9 | 4.27 to 4.32 | 14.3 | 5.46 every 1,024 | 17.8 |
| `0x0b` | 1 x 1,048,576 | 2^20 | 9,801 | 417 | 5,667 | 5,574 | 3.31 to 3.33 | 3,440 | none | 310 |
| `0x23` | 3 x 4,096 | 2^36 | 28,665 | 20,319 | 22.1 | 66.0 | 5.12 to 5.25 | 52.6 | 22.0 every 4,096 | 21.5 |
| `0x30` | 4 x 512 | 2^36 | 37,229 | 28,488 | 5.50 | 22.0 | 5.89 to 6.17 | 22.0 | 5.51 every 512 | 19.8 |
<!-- end -->

## Pauses

Rare requests, kept out of the quantiles above so that they stay visible.
For `0x22`: ordinal 1,024 switches to the slot's second tree, which is
already cached. Ordinal 2,048 replaces the bottom slot. Ordinal 4,194,304
replaces the two lowest slots.

<!-- table pauses -->
| Profile | Request | Ordinal | Source | Trees built | Samples | Processor: median (range) | p95 / p99 | Unit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `0x11` | bottom-rollover | 1,024, 2,048, 3,072 | measured, ext4 | 1 | 3 | 5.46 (5.46 to 5.53) | - / - | s |
| `0x12` | block-switch | 1,024, 3,072, 5,120 | measured, ext4 | 0 | 3 | 4.13 (3.93 to 4.71) | - / - | ms |
| `0x12` | bottom-rollover | 2,048, 4,096, 6,144 | measured, ext4 | 2 | 3 | 10.9 (10.9 to 11.0) | - / - | s |
| `0x20` | bottom-rollover | 511 from 512 to 261,632 | measured, tmpfs | 1 | 511 | 5.53 (5.43 to 5.75) | 5.63 / 5.71 | s |
| `0x20` | upper-rollover | 262,144 | measured, tmpfs | 2 | 1 | 10.9 | - / - | s |
| `0x21` | bottom-rollover | 1,024, 2,048, 3,072 | measured, ext4 | 1 | 3 | 5.58 (5.50 to 5.58) | - / - | s |
| `0x21` | bottom-rollover as the first request of a process | 1,047,552 | fixture, ext4 | 2 | 1 | 10.9 | - / - | s |
| `0x21` | upper-rollover of 1 level, the process started inside the upper slot | 1,048,576 | fixture, ext4 | 3 | 1 | 16.4 | - / - | s |
| `0x22` | block-switch | 1,024, 3,072, 5,120 | measured, ext4 | 0 | 3 | 5.64 (5.18 to 5.78) | - / - | ms |
| `0x22` | bottom-rollover | 2,048, 4,096, 6,144 | measured, ext4 | 2 | 3 | 11.0 (11.0 to 11.1) | - / - | s |
| `0x22` | bottom-rollover as the first request of a process | 4,192,256 | fixture, ext4 | 4 | 1 | 21.9 | - / - | s |
| `0x22` | upper-rollover of 1 level, the process started inside the upper slot | 4,194,304 | fixture, ext4 | 6 | 1 | 33.0 | - / - | s |
| `0x23` | block-switch | 1,024, 2,048, 3,072, 5,120, 6,144, 7,168 | measured, ext4 | 0 | 6 | 5.40 (5.17 to 5.60) | - / - | ms |
| `0x23` | bottom-rollover | 4,096, 8,192 | measured, ext4 | 4 | 2 | 22.0 (21.8 to 22.2) | - / - | s |
| `0x23` | bottom-rollover as the first request of a process | 16,773,120 | fixture, ext4 | 8 | 1 | 44.2 | - / - | s |
| `0x23` | upper-rollover of 1 level, the process started inside the upper slot | 16,777,216 | fixture, ext4 | 12 | 1 | 65.7 | - / - | s |
| `0x30` | bottom-rollover | 512, 1,024, 1,536 | measured, ext4 | 1 | 3 | 5.51 (5.48 to 5.59) | - / - | s |
| `0x30` | bottom-rollover as the first request of a process | 261,632 | fixture, ext4 | 2 | 1 | 10.9 | - / - | s |
| `0x30` | upper-rollover of 1 level, the process started inside the upper slot | 262,144 | fixture, ext4 | 3 | 1 | 16.5 | - / - | s |
| `0x30` | bottom-rollover as the first request of a process | 134,217,216 | fixture, ext4 | 2 | 1 | 11.0 | - / - | s |
| `0x30` | upper-rollover of 2 levels, the process started inside the upper slot | 134,217,728 | fixture, ext4 | 4 | 1 | 21.9 | - / - | s |
<!-- end -->

A **fixture** row reached its ordinal by a [jump](#the-fixture). In a
process that has signed since the upper slot opened, the slot that
certifies the new ones is still cached: `long-0x20` shows that case with no
fixture. A process started later builds that slot too, as the fixture rows
do.

The first signature of a later process builds the bottom slot, and one slot
more for each slot the request has to open:

<!-- table restart -->
| Profile | Slots the request opens | Source | Trees built | First signature of the process (s) |
| --- | --- | --- | --- | --- |
| `0x00` | 0 | measured | 1 | 5.49 (5.46 to 5.51) |
| `0x01` | 0 | measured | 1 | 5.48 (5.45 to 5.52) |
| `0x11` | 0 | measured | 1 | 5.51 (5.46 to 5.55) |
| `0x11` | 0 | fixture | 1 | 5.54 |
| `0x11` | 1 | fixture | 2 | 10.9 |
| `0x12` | 0 | measured | 2 | 11.0 (10.9 to 11.1) |
| `0x12` | 0 | fixture | 2 | 10.9 |
| `0x12` | 1 | fixture | 4 | 21.8 |
| `0x21` | 0 | measured | 1 | 5.50 (5.47 to 5.54) |
| `0x21` | 0 | fixture | 1 | 5.54 |
| `0x21` | 1 | fixture | 2 | 11.1 |
| `0x21` | 2 | fixture | 3 | 16.4 |
| `0x22` | 0 | measured | 2 | 11.0 (11.0 to 11.0) |
| `0x22` | 0 | fixture | 2 | 11.0 |
| `0x22` | 1 | fixture | 4 | 22.1 |
| `0x22` | 2 | fixture | 6 | 33.0 |
| `0x23` | 0 | measured | 4 | 21.8 (21.8 to 21.9) |
| `0x23` | 0 | fixture | 4 | 22.0 |
| `0x23` | 1 | fixture | 8 | 43.6 |
| `0x23` | 2 | fixture | 12 | 67.2 |
| `0x30` | 0 | measured | 1 | 5.47 (5.46 to 5.48) |
| `0x30` | 0 | fixture | 1 | 5.55 |
| `0x30` | 1 | fixture | 2 | 11.2 |
| `0x30` | 2 | fixture | 3 | 16.4 |
| `0x30` | 3 | fixture | 4 | 21.8 |
<!-- end -->

## Shortening pauses

**Use [`--parallel`](REFERENCE.md#building-trees-in-parallel) when four
cores and the extra memory are available.** On `0x22` the first signature
took 10.5 s instead of 38.7 s and the bottom rollover 3.53 s instead of
12.7 s. The signer peaked at 32.5 MiB instead of 20.5 MiB. The option
also shortens creation and restart, needs no idle window and leaves no
new state on disk. Keep the single-core default for constrained hosts.
These figures cover the local reference publisher. The
[PostgreSQL service](POSTGRES.md#building-trees-in-parallel) has its own
[paired measurements](POSTGRES-BENCHMARK.md#four-way-tree-builds-on-the-service).

Each cell below gives **serial / parallel**. This separate experiment
predates [disclosure checkpoints](#disclosure-checkpoints) and measures
wall time, including the local store. Compare within a row. The main
series reports CPU time on a different type of core.

<!-- table tree-parallel -->
| Profile | Create | First | Restart | Bottom | Peak signer MiB |
| --- | --- | --- | --- | --- | --- |
| `0x00` | 6.85 s / 1.82 s | 6.53 s / 1.78 s | 6.37 s / 1.83 s | - / - | 17.2 / 29.4 |
| `0x01` | 6.48 s / 2.08 s | 6.44 s / 1.81 s | 7.03 s / 1.75 s | - / - | 17.3 / 29.4 |
| `0x11` | 6.48 s / 1.77 s | 12.81 s / 3.85 s | 6.46 s / 1.82 s | 6.45 s / 1.77 s | 18.6 / 30.8 |
| `0x12` | 12.84 s / 3.45 s | 26.68 s / 6.94 s | 12.88 s / 3.43 s | 16.34 s / 3.51 s | 19.3 / 35.4 |
| `0x20` | 6.39 s / 1.88 s | 19.18 s / 5.73 s | 6.40 s / 1.91 s | 6.43 s / 1.99 s | 19.6 / 31.7 |
| `0x21` | 6.49 s / 1.76 s | 19.42 s / 5.22 s | 6.54 s / 1.75 s | 6.49 s / 1.77 s | 19.6 / 31.6 |
| `0x22` | 12.79 s / 3.46 s | 38.66 s / 10.47 s | 12.78 s / 3.46 s | 12.71 s / 3.53 s | 20.5 / 32.5 |
| `0x23` | 25.92 s / 6.98 s | 78.46 s / 20.72 s | 25.71 s / 7.81 s | 26.29 s / 7.45 s | 22.3 / 34.4 |
| `0x30` | 6.48 s / 1.90 s | 25.80 s / 7.65 s | 6.71 s / 2.06 s | 6.69 s / 2.53 s | 21.3 / 33.4 |
<!-- end -->

A repeat of `0x22` on performance cores 4–7 under load gave a smaller
gain. The first signature took 34.11 s on one core and 20.16 s on four.
The four jobs together received 35.43 s of processor time in those
20.16 s. Both transcripts matched the runs above. Scheduling four jobs
does not guarantee four available cores.

In a separate `0x11` check with four jobs, the publisher signed 3,073
consecutive documents. Resident memory after the first signature and
after the next three bottom rollovers was 31,300, 31,364, 31,436 and
31,436 KiB. Each reply left just the calling thread. This checks for
short-run growth and gives no bound on long-run allocator overhead.

### One or four cores at heights 16 and 20

Each pair shows **one core / four cores** for the local publisher with
[disclosure checkpoints](#disclosure-checkpoints). Each time is a single
observation. Speedup divides the one-core elapsed time by the four-core
elapsed time.

**Height 16 (`0x07`).** Use `--parallel` when four cores are available
and there is room above the 48.0 MiB signer peak. Each wait fell from
nearly six minutes to under two. Keep the default when memory or shared
CPU time matters more. Its signer peaked at 35.9 MiB and the parallel
builds used 22–26% more total CPU time.

**Height 20 (`0x0b`).** Use `--parallel` when a wait of about half an hour
fits and the signer has headroom above 325.9 MiB. Serial signing still
peaked at 313.9 MiB and took over 90 minutes on each cold start. If a
short restart matters, choose a shorter tree. Four cores saved over an
hour per operation here but used 22–23% more CPU time.

<!-- table tree-tall -->
| Profile | Operation | Elapsed (s) | Process CPU (s) | Peak RSS (MiB) | Elapsed speedup |
| --- | --- | --- | --- | --- | --- |
| `0x07` | create | 356.9 / 115.3 | 356.8 / 449.1 | 16.6 / 28.7 | 3.10× |
| `0x07` | first | 352.8 / 109.5 | 352.7 / 429.9 | 35.8 / 48.0 | 3.22× |
| `0x07` | restart | 350.3 / 109.7 | 350.3 / 431.2 | 35.9 / 47.8 | 3.19× |
| `0x0b` | create | 5,722.3 / 1,810.1 | 5,722.2 / 7,057.2 | 16.7 / 28.8 | 3.16× |
| `0x0b` | first | 5,602.7 / 1,725.2 | 5,600.9 / 6,867.2 | 313.9 / 325.9 | 3.25× |
| `0x0b` | restart | 5,497.0 / 1,711.4 | 5,495.4 / 6,724.1 | 313.8 / 325.9 | 3.21× |
<!-- end -->

The two modes ran concurrently on separate performance cores of the
Intel Core Ultra 7 265K. The default publisher used CPU 5 and
`--parallel` used CPUs 0–3. Both used the same ext4 drive.
Elapsed time includes scheduling delays and the store. CPU time sums
user and system time across the process, including all workers. Peak
RSS is Linux `VmHWM` through the reply, with a new process for each row
and mode. Other work, including a run of the earlier publisher on CPU 4,
shared the machine. Dividing CPU time by elapsed time gives close to
one core in the serial runs and 3.90–3.98 cores in the parallel runs.

Creation runs from process start to the public key. The next process
opens the store and signs at address 0. After it exits, a third opens
the same store and signs at address 1. Both signature timings run from
the `plain` request to the full reply, excluding the open. Each operation
builds one whole tree. Creation can discard subtrees as it goes. Signing
keeps the tree in memory, then loses it on exit.

[Repeat the comparison](#repeat-the-tall-tree-comparison) or inspect
[the four runs](bench/tall/). These measurements apply to the two
single-tree profiles on the local test store. The
[sizing calculator](SIZING.md) still uses the main single-core series
for this store.

### What moves off the signing request

All eight combinations on `0x23`, with four trees per slot and three
levels. Preparation is a separate, synchronous request in an idle window
just after the first signature. Add that column to the rollover if there
is no idle time. A dash means the operation did not run.

<!-- table tree-options -->
| Mode | Create | First | Restart | Prepare bottom | Bottom | Peak MiB, create / sign | Cache KiB |
| --- | --- | --- | --- | --- | --- | --- | --- |
| serial | 25.92 s | 78.46 s | 25.71 s | - | 26.29 s | 16.1 / 22.3 | 0 |
| parallel | 6.98 s | 20.72 s | 7.81 s | - | 7.45 s | 28.7 / 34.4 | 0 |
| ahead | 25.71 s | 78.81 s | 25.61 s | 26.44 s | 92.38 ms | 16.3 / 23.3 | 0 |
| disk | 26.00 s | 51.08 s | 64.31 ms | - | 25.90 s | 17.6 / 22.0 | 1536 |
| parallel+ahead | 7.03 s | 21.11 s | 9.84 s | 6.90 s | 88.12 ms | 28.6 / 35.5 | 0 |
| parallel+disk | 8.83 s | 14.04 s | 55.32 ms | - | 8.85 s | 29.8 / 34.0 | 1536 |
| ahead+disk | 25.37 s | 51.62 s | 56.05 ms | 25.69 s | 103.39 ms | 17.6 / 23.3 | 1536 |
| parallel+ahead+disk | 7.03 s | 14.08 s | 58.97 ms | 7.03 s | 90.19 ms | 29.9 / 35.2 | 1536 |
<!-- end -->

The same comparison at the **upper rollover** of `0x20`. A [forward
jump](#the-fixture) leaves the last child of the first upper slot to
open at ordinal 261,632. A new process opens it, signs the remaining
511 positions, then crosses 262,144. It needs the root again to certify
the new upper slot. The gapless `long-0x20` run still held that
root. All three timings here depend on the fixture.

<!-- table tree-upper -->
| Mode | Cold bottom rollover | Prepare upper | Upper rollover | Peak MiB |
| --- | --- | --- | --- | --- |
| serial | 14.95 s | - | 19.98 s | 19.5 |
| parallel | 3.78 s | - | 5.75 s | 31.6 |
| ahead | 14.94 s | 21.69 s | 99.18 ms | 20.1 |
| disk | 6.47 s | - | 12.81 s | 19.5 |
| parallel+ahead | 3.51 s | 5.19 s | 78.04 ms | 32.3 |
| parallel+disk | 1.82 s | - | 3.62 s | 31.5 |
| ahead+disk | 6.43 s | 12.71 s | 130.69 ms | 20.2 |
| parallel+ahead+disk | 1.80 s | 3.46 s | 69.40 ms | 32.3 |
<!-- end -->

The standard [`far-*` fixtures](model/bench_reference.py) below give
**serial / parallel**. Each starts a new process at the last bottom
slot before an upper rollover. The cold bottom column includes rebuilding
its certifying slot. The upper column includes rebuilding the next
parent, still cold in that process. The peak covers this whole process.
The [raw runs](bench/upper.json) cover the same eight modes for every
row, including both upper levels of `0x30`. They include scheduler wait
and timing uncertainty for the single-threaded runs. The driver's
single-thread uncertainty calculation counts useful overlap as error
when workers run together, so the tables use unadjusted wall time.

<!-- table tree-far -->
| Profile | Ordinal | Upper levels replaced | Cold bottom | Upper | Peak signer MiB |
| --- | --- | --- | --- | --- | --- |
| `0x21` | 1,048,576 | 1 | 12.78 s / 3.54 s | 19.28 s / 5.32 s | 19.6 / 31.3 |
| `0x22` | 4,194,304 | 1 | 25.74 s / 6.95 s | 38.66 s / 10.91 s | 20.5 / 32.5 |
| `0x23` | 16,777,216 | 1 | 50.93 s / 13.96 s | 76.25 s / 21.13 s | 22.2 / 34.3 |
| `0x30` | 262,144 | 1 | 12.83 s / 3.47 s | 19.27 s / 5.26 s | 20.8 / 33.0 |
| `0x30` | 134,217,728 | 2 | 12.75 s / 3.45 s | 25.45 s / 7.14 s | 21.1 / 33.0 |
<!-- end -->

### What the signer keeps

- **Parallel.** Split the two highest joins of each tree. Three extra
  Lean jobs and the calling thread work on four disjoint quarters. Each
  has a WOTS+ and L-tree workspace. Creation retains only subtree roots.
  Signing keeps the same complete trees as before. The extra peak includes
  thread and allocator overhead. The other signing work stays serial.
- **Ahead.** Keep the missing slots on the next path in memory alongside
  the live path, including their derived block seeds. The next bottom slot
  usually costs one extra slot. At an upper rollover a cold parent and
  several new descendants can be needed. This moves the wait to idle
  time and loses the work on restart. A synchronous signer with no
  predictable idle window gains little, so this stays a bench command.
- **Disk.** At creation keep the full public tree for each block. On
  restart, read the bottom slot from disk and derive its seeds again.
  This saves the root build on the first signature and almost all the
  tree work on an ordinary restart. A new slot still needs building.
  The extra files and trust in authenticated cache contents buy no
  reduction in that cost. This also stays in the benchmark.
- **Together.** A prepared path can hide the remaining slot builds.
  Writing the prediction can evict an active slot from disk. A restart
  before rollover then has a cache miss, even if the old certificates
  are still current. Size for a miss whenever a pause is a hard limit.

### Why the same signatures and recovery rules apply

[Lean](lean/Cylor/Merkle.lean) uses one recursion for serial and scheduled
trees. Both children have the original index bounds and join at the
original level and index, left then right. `buildUsing_related` covers
every node and `buildRootUsing_related` the streaming traversal.
[`rootUsing_related`](lean/Cylor/Setup.lean) and
[`slotKeysUsing_related`](lean/Cylor/SigningKeys.lean) lift the result
to the encoded root and the complete slot, including the ordered blocks,
seeds and authentication paths. The [native join](lean/crypto/TreeJobs.lean)
waits for both children even on error. `fourWay_sound` assumes that
waiting returns the submitted task's result. Together with the existing
[digest assumption](SETUP.md#when-a-digest-call-fails), this gives failure
or the exact serial result. [`scheduled_root` and `scheduled_slot`](lean/crypto/CylorLocal.lean)
apply these results to the two functions the publisher calls. Worker
completion order and the order in which digest calls fail can vary.

The [two experiments](lean/crypto/BenchPauses.lean) share the same
[signer](SIGNER.md). Advance preparation calls `plan` on a copy of the
branch with the bottom exhausted. It never executes the plan. A hit
requires the exact slot path in the same instance, so it substitutes
the same deterministic slot keys. A wrong prediction is unused.
**Only the request that reaches rollover reserves its parent position**,
after preparing the actual call and before entering XMSS. Building or
loading a tree has no journal entry. The same frames, blocks and positions
give the same records, so the next branch and the certificates copied
from it are the same at each step.

The current serial, parallel and advance builds keep disclosure
checkpoints in process memory. Even a disk hit requires rebuilding
the chain. The disk experiment writes one file per level and block number. Its
131,072 bytes are a public 64-byte HMAC-SHA-512 tag and 2,047 public
64-byte nodes in preorder. The HMAC key is a separate HKDF expansion
under the seed with label `bench-nodes-v1`, profile, full slot path and
block number. The files contain no seed, disclosure point, allocation state or certificate.
A hit requires the exact length and tag over **all** nodes before decoding.
This argument assumes authentic tags for that scope and a correct codec.
The [tests](model/test_pauses.py) check the tag and recompute every
internal join independently up to the certified root. A stale slot,
a truncated file and a damaged leaf with the root intact each rebuild.
A writer stages a replacement in the disposable cache directory. No
durability is required. A kill can leave the old file, the new one or
a miss. None can select a signing position.

A kill during any build, preparation or load leaves the current call
unreserved. Earlier writes keep their [ordinary meaning](LOCAL.md).
After the burn a lost call stays spent. After activation the installed
certificate is reused. Tests kill a live parallel build, a staged cache
write, a cache hit, advance preparation, a parent reservation, a document
reservation and a child activation. Restoring an old **signing store**
remains unsafe. None of these measurements establishes a security level.

### Reproduce the comparison

```sh
make -C security bench-pauses
```

The [driver](model/bench_pauses.py) repeats the pause-producing parts
of the standard `sign-*` cases, plus the `0x20` fixture above. It closes
after creation, signs from position zero through the first bottom
rollover where one exists, closes, then signs once on restart. A second
series (`--far`) repeats every standard upper rollover through the
first signature of the new upper slot. For each case the driver uses
the same disposable seed and inputs in eight independent stores.
It checks the address in Lean and Python at each sampled signature,
the stored certificates, counter and cumulative XMSS calls. The report
requires matching SHA-512 transcripts of the key and **every** signature,
including the fill. The 72 runs produced 94,360 signatures in total.
All eight transcripts matched for each profile. Lean and Python agreed
on the 280 sampled signatures. The CLI test also compares complete bytes
directly. The 40 separate upper rollover runs added 65,624 signatures
and 168 verified samples. All eight transcripts again matched for each
fixture, including every signature after each forward jump.

One sample per event, per mode. Intel Core Ultra 7 265K, Linux, ext4,
Lean 4.15 and OpenSSL 3.5.5. Four serial runs used efficiency cores
8 to 11 individually. Two groups of parallel runs used 12–15 and 16–19.
The groups overlapped and shared a drive with other work. To pick the
same CPUs for a mode use, for example,
`python3 -B security/model/bench_pauses.py parallel --cpus 12,13,14,15`
after building the drivers. Wall time
includes contention. `peak_kib` is the process high-water mark through
that reply from Linux `VmHWM`, including all workers. A group peak is
the largest of these readings. Cache sizes count file bytes, excluding
the temporary replacement. These single observations give neither tail
latency nor a bound for other machines or heights.

[`bench/pauses.json`](bench/pauses.json) and [`bench/upper.json`](bench/upper.json)
record each series' build, affinities, raw samples and replay checks.
The two commits used identical signer and benchmark binaries. The
command above writes fresh sets to `security/.build/bench/pauses/`.
To replace the comparison, copy both files to `security/bench/` and run
`make -C security bench-report`.
In [`summary.json`](bench/summary.json) use
`tree_options.profiles[profile][mode]` for wall milliseconds, peaks in
KiB and cache bytes. The `0x20` jump is under `fixture`. The standard
upper rollovers are in `tree_options.upper_rollovers.cases`. Only
`serial` and `parallel` are available in the reference. Missing timings
are unknown. The original series and sizing fits remain single-core.

### Repeat the tall tree comparison

`make -C security bench-tall-check` replays the recorded public bytes in
`cylorRef offline` and the [Python model](model/cylor.py), then checks
the summary and tables. It needs no signing store or tree builds.

The full [benchmark](model/bench_tall.py) takes hours and runs only
on request. These Linux commands reproduce the overlapping runs. Choose
five available physical cores of the same type and run from the repository
root. Check `lscpu -e=CPU,CORE,SOCKET` before picking CPU numbers. The
driver rejects parallel workers that share a physical core.

```sh
(
  set -e
  make -C security bench-build
  python3 -B security/model/bench_tall.py --mode serial --cpus 5 &
  serial=$!
  python3 -B security/model/bench_tall.py --mode parallel --cpus 0,1,2,3
  wait "$serial"
  python3 -B security/model/bench_tall.py --check security/.build/bench/tall
)
```

With four cores, omit `--mode` and run the driver once with
`--cpus 0,1,2,3` to measure the two modes in turn. Each profile uses
one public disposable seed in two fresh, independent stores. Both
sign the same documents under the five-byte context `bench`. Each
document repeats its eight-byte big-endian ordinal four times.
The keys and both signatures matched byte for byte across modes for
each profile. Lean and Python verified all eight signatures at addresses
0 and 1. These are resource measurements and establish no security level.

Each [raw file](bench/tall/) includes the key and signatures, build,
machine, CPU affinity, store and load before and after each operation.
To replace the measurements, copy the four checked JSON files from
`security/.build/bench/tall/` to `security/bench/tall/` and run
`make -C security bench-report`. The summary keeps these observations
under `tree_options.tall.profiles[profile][mode]`.

## One tree of height 16 or 20

This is the main single-core series. For the matched timings see
[one or four cores](#one-or-four-cores-at-heights-16-and-20).
`0x07` is one height-16 tree and `0x0b` one height-20 tree. A run builds
its tree whole twice, once for the key and once by the first signature.
One run signs the first positions. The other [jumps](#the-fixture) and
signs the last. Every later process builds the tree again before it signs.

<!-- table tall -->
| Profile | Tree height | Root generation (s) | First signature (s) | Positions | Source | Samples | Signature (ms): median / p95 / p99 | Verification (ms): median / p95 / p99 | Signer resident: started / signing (MiB) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `0x07` | 16 | 353 | 350 | 0 to 255 | measured | 253 | 3.28 / 3.67 / - | 4.16 / 4.72 / - | 16.0 / 35.0 |
| `0x07` | 16 | 353 | 350 | 65,280 to 65,535 | fixture | 253 | 3.34 / 3.57 / - | 224 / 229 / - | 16.1 / 35.1 |
| `0x0b` | 20 | 5,667 | 5,574 | 0 to 31 | measured | 31 | 3.31 / - / - | 3.83 / - / - | 16.0 / 310 |
| `0x0b` | 20 | 5,667 | 5,574 | 1,048,544 to 1,048,575 | fixture | 31 | 3.33 / - / - | 3,508 / - / - | 16.0 / 311 |
<!-- end -->

## Disclosure checkpoints

[Before this change](baselines/7b8fe7c.tar.gz)
the signer derived the tail and walked `width − 1 − j` links on every
call. With the [checkpointed signer](SIGNER.md#disclosure-checkpoints),
median steady CPU time fell from 4.15 to **3.44 ms** for `0x00` and
from 12.2 to **5.22 ms** for `0x23`. After the first signature built
the slot, the early median fell from 227 to **3.28 ms** for `0x07`
and from 3,568 to **3.31 ms** for `0x0b`. The runs used the same
machine and independent disposable keys. The load varied.

A restart rebuilds the bottom chain when the slot is needed. For each
profile `cylorBench` times five calls to the signer's `Instance.checkpoints`
on the first bottom path, starting with an open instance. Each call
includes deriving the tail, walking to the endpoint and saving the
points. This is one part of the restart time already included above.
The previous signer also had to walk to the endpoint to check the
descriptor. The byte counts below are calculated digest payloads.
The resident measurements include the arrays and runtime overhead.

<!-- table checkpoints -->
| Profile | Width | Points per slot | Digest bytes per slot | Digest bytes on the full path | Rebuild bottom chain alone (ms), median and range |
| --- | --- | --- | --- | --- | --- |
| `0x00` | 512 | 16 | 1,024 | 1,024 | 1.73 (1.71 to 1.74) |
| `0x20` | 512 | 16 | 1,024 | 3,072 | 1.78 (1.77 to 1.79) |
| `0x30` | 512 | 16 | 1,024 | 4,096 | 1.84 (1.83 to 1.86) |
| `0x01` | 1,024 | 32 | 2,048 | 2,048 | 3.47 (3.46 to 3.49) |
| `0x11` | 1,024 | 32 | 2,048 | 4,096 | 3.50 (3.48 to 3.54) |
| `0x21` | 1,024 | 32 | 2,048 | 6,144 | 3.55 (3.54 to 3.57) |
| `0x12` | 2,048 | 64 | 4,096 | 8,192 | 7.02 (6.97 to 7.06) |
| `0x22` | 2,048 | 64 | 4,096 | 12,288 | 7.11 (7.09 to 7.15) |
| `0x23` | 4,096 | 128 | 8,192 | 24,576 | 14.2 (14.1 to 14.2) |
| `0x07` | 65,536 | 2,048 | 131,072 | 131,072 | 220 (219 to 220) |
| `0x0b` | 1,048,576 | 32,768 | 2,097,152 | 2,097,152 | 3,530 (3,523 to 3,540) |
<!-- end -->

The [summary](bench/summary.json) adds `checkpoints` to each entry
in `profiles` and `tall`. The layout's `worst_links` still counts
verification at the last address. Use `bytes_per_slot` for an ordinary
restart, `full_path_bytes` when every level is cached and `rebuild_bottom_ms`
for the isolated chain time. The change concerns time and memory only.
It gives no security level.

## Memory and state

<!-- table state -->
| Profile | Signature (bytes) | Signer store: new / signing (bytes) | Signer resident: started / new root / restarted / peak of the run (MiB) | Tree cache payload, calculated (MiB) | Key generation peak (MiB) | Verifier peak (MiB) |
| --- | --- | --- | --- | --- | --- | --- |
| `0x00` | 9,161 | 417 / 417 | 16.1 / 17.0 / 17.0 / 17.0 | 0.12 | 16.1 | 16.8 |
| `0x01` | 9,161 | 417 / 417 | 16.1 / 17.0 / 16.9 / 17.1 | 0.12 | 16.1 | 16.9 |
| `0x11` | 18,517 | 417 / 9,774 | 16.0 / 17.8 / 17.7 / 18.5 | 0.25 | 16.1 | 17.4 |
| `0x12` | 18,649 | 549 / 10,038 | 16.1 / 18.5 / 18.0 / 19.2 | 0.50 | 16.1 | 17.4 |
| `0x20` | 27,873 | 417 / 19,131 | 16.1 / 18.9 / - / 19.6 | 0.37 | 16.0 | 18.0 |
| `0x21` | 27,873 | 417 / 19,131 | 16.1 / 18.9 / 18.2 / 19.6 | 0.37 | 16.0 | 18.0 |
| `0x22` | 28,137 | 549 / 19,527 | 16.1 / 19.7 / 18.7 / 20.5 | 0.75 | 16.1 | 18.1 |
| `0x23` | 28,665 | 813 / 20,319 | 16.1 / 21.5 / 19.3 / 22.3 | 1.50 | 16.1 | 18.0 |
| `0x30` | 37,229 | 417 / 28,488 | 16.1 / 19.8 / 19.1 / 21.2 | 0.50 | 16.1 | 18.7 |
<!-- end -->

The signer's store holds the key and, from the first signature on, one
certificate for each level below the root: `new` is before that signature
and `signing` after it. No later signature adds to it.

The reference caches trees and disclosure points in memory only. `new root` is the
process that made the root's first signature: it holds the trees of every
level. `restarted` is a later process: it holds the bottom slot's trees
and gains a slot's each time it opens one. The fit in `units.resident_fit` uses depth
and the count of cached trees, including the associated chain memory in
the observations. Adding the checkpoint payload again would double count
it. The calculated tree payload counts 64 bytes per node.

## Histories

Publication, a full audit by a reader that keeps one record (`compact`) or
all of them (`archive`), and bridges over a gap. These test-store timings
and peaks predate packed storage in the shared Lean reader. The
[new comparison](POSTGRES-BENCHMARK.md#packed-archives) measures the
PostgreSQL service. The test store still rewrites a whole image on commit.

<!-- table history -->
| Profile | Store | Records | Publication by rows already committed (ms) | Growth per row (ms) | Full audit per record, compact (ms): median / p95 / p99 | Full audit per record, archive: first / middle / last (ms) | Reopen: compact / archive (ms) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `0x01` | ext4 | 512 | 1: 25.4, 128: 112, 256: 237, 511: 479 | 0.91 | 13.2 / 15.0 / 17.5 | 13.2 / 129 / 259 | 16.4 / 2,337 |
| `0x01` | tmpfs | 512 | 1: 7.96, 128: 95.0, 256: 208, 511: 447 | 0.84 | 4.89 / 5.67 / 5.77 | 4.48 / 115 / 244 | 11.3 / 2,318 |
| `0x22` | ext4 | 256 | 1: 38.7, 64: 175, 128: 343, 255: 693 | 2.71 | 21.5 / 23.7 / - | 21.8 / 194 / 384 | 22.7 / 2,903 |
<!-- end -->

Publication and the archive reader slow down with length because the test
store reads and writes its whole image on every commit. That is the store,
not the history rules: the compact reader's image stays one record long,
and its time grows only with the signature's position, as any
verification's does. Memory follows the same image:

<!-- table history-bytes -->
| Profile | Package | Skip entry | Publisher: new, then fixed + per record | Compact reader, any length | Archive reader: first record + per record |
| --- | --- | --- | --- | --- | --- |
| `0x01` | 9,273 | 68 | 417, then 417 + 9,426 | 9,769 | 9,769 + 9,321 |
| `0x22` | 28,249 | 76 | 549, then 19,527 + 28,410 | 28,877 | 28,877 + 28,297 |
<!-- end -->

<!-- table history-memory -->
| Profile | Records | Publisher resident by records (MiB) | Growth per record (MiB) | Peak: publisher / archive reader / compact reader (MiB) |
| --- | --- | --- | --- | --- |
| `0x01` | 512 | 1: 17.4, 128: 105, 256: 168, 512: 280 | 0.53 | 343 / 344 / 17.6 |
| `0x22` | 256 | 1: 20.8, 64: 142, 128: 224, 256: 392 | 1.47 | 455 / 455 / 19.9 |
<!-- end -->

A bridge over a gap costs one skip entry, and about 18 us of the reader's
time, for each record it skips:

<!-- table bridges -->
| Profile | Records skipped | Bridge (bytes) | Reader accepts (ms) | Offline comparison (ms) |
| --- | --- | --- | --- | --- |
| `0x01` | 0 | 0 | 4.29 (4.27 to 4.38) | 7.87 (7.76 to 8.71) |
| `0x01` | 1 | 68 | 4.44 (4.39 to 4.57) | 8.14 (8.07 to 8.24) |
| `0x01` | 4 | 272 | 4.32 (4.18 to 4.38) | 8.13 (8.12 to 8.23) |
| `0x01` | 16 | 1,088 | 4.42 (4.18 to 4.54) | 8.25 (8.14 to 8.35) |
| `0x01` | 64 | 4,352 | 5.28 (5.23 to 5.36) | 9.08 (9.02 to 9.17) |
| `0x01` | 256 | 17,408 | 8.85 (8.78 to 8.92) | 12.6 (12.6 to 12.7) |
| `0x01` | 510 | 34,680 | 13.6 (13.2 to 13.7) | 17.3 (17.2 to 17.5) |
| `0x22` | 0 | 0 | 12.3 (12.1 to 12.5) | 23.0 (22.9 to 24.3) |
| `0x22` | 1 | 76 | 11.9 (11.7 to 12.3) | 23.0 (22.9 to 23.0) |
| `0x22` | 4 | 304 | 11.9 (11.5 to 12.1) | 23.2 (22.9 to 23.3) |
| `0x22` | 16 | 1,216 | 12.5 (12.2 to 12.6) | 23.7 (23.7 to 24.0) |
| `0x22` | 64 | 4,864 | 13.1 (12.8 to 13.2) | 24.4 (24.4 to 24.5) |
| `0x22` | 254 | 19,304 | 16.6 (16.3 to 16.7) | 28.1 (27.8 to 28.2) |
<!-- end -->

## The store's share

The same requests with a drive behind the store (ext4) and without (tmpfs).
Off the processor, tmpfs leaves only the pipe and the driver's reading of
the reply. What ext4 adds to that is the drive.

<!-- table store -->
| Profile | Store | Request to reply (ms): median / p95 / p99 | Of it, off the processor (ms) | Processor (ms) | Wall time lost to other work |
| --- | --- | --- | --- | --- | --- |
| `0x00` | ext4 | 11.9 / 13.4 / 17.0 | 8.49 / 10.1 / 13.6 | 3.44 | 4% |
| `0x01` | ext4 | 15.0 / 31.2 / 40.9 | 11.7 / 27.8 / 37.5 | 3.40 | 13% |
| `0x01` | tmpfs | 3.16 / 3.37 / 3.52 | 0.03 / 0.14 / 0.19 | 3.12 | 0% |
| `0x11` | ext4 | 16.9 / 35.2 / 45.1 | 12.7 / 30.7 / 40.5 | 4.30 | 5% |
| `0x12` | ext4 | 18.8 / 30.6 / 40.0 | 14.4 / 26.1 / 35.6 | 4.36 | 7% |
| `0x20` | tmpfs | 4.86 / 5.17 / 5.65 | 0.05 / 0.17 / 0.22 | 4.79 | 10% |
| `0x21` | ext4 | 18.8 / 27.0 / 34.4 | 13.4 / 21.4 / 29.0 | 5.39 | 14% |
| `0x22` | ext4 | 18.9 / 30.9 / 44.1 | 13.6 / 25.6 / 38.9 | 5.34 | 19% |
| `0x23` | ext4 | 17.6 / 25.6 / 34.5 | 12.4 / 20.3 / 29.2 | 5.22 | 18% |
| `0x30` | ext4 | 14.1 / 16.0 / 18.4 | 8.22 / 9.95 / 12.0 | 5.95 | 5% |
<!-- end -->

## Isolated timings

`cylorBench` runs these in one process with no store, no session and no
line protocol. Nothing above is built from them: they are here to compare
with.

<!-- table isolated -->
| Series | One | Samples | Median | Range |
| --- | --- | --- | --- | --- |
| `sha512-160` | operation | 20 | 447 ns | 446 ns to 475 ns |
| `sha512-192` | operation | 20 | 447 ns | 446 ns to 448 ns |
| `sha512-256` | operation | 20 | 534 ns | 532 ns to 535 ns |
| `sha3-512-210` | operation | 20 | 740 ns | 736 ns to 748 ns |
| `link` | operation | 20 | 3,484 ns | 3,470 ns to 3,500 ns |
| `leaf` | operation | 64 | 5.31 ms | 5.26 ms to 5.41 ms |
| `tree-root-h10` | operation | 5 | 5.45 s | 5.43 s to 5.50 s |
| `tree-cached-h10` | operation | 5 | 5.49 s | 5.44 s to 5.49 s |
| `xmss-sign-h10` | operation | 256 | 2.58 ms | 2.26 ms to 2.99 ms |
| `xmss-verify-h10` | operation | 256 | 3.06 ms | 2.61 ms to 3.47 ms |
| `hex-encode-9161` | byte | 20 | 32 ns | 32 ns to 35 ns |
| `hex-decode-9161` | byte | 20 | 20 ns | 20 ns to 21 ns |
| `hex-encode-28137` | byte | 20 | 32 ns | 32 ns to 35 ns |
| `hex-decode-28137` | byte | 20 | 20 ns | 20 ns to 21 ns |
<!-- end -->

Document length, on `0x01`. Each kibibyte adds about 119 us to a signature
and 89 us to a verification. Reading its hex from the request line is 21 us
of that.

<!-- table payload -->
| Document (bytes) | Signature (ms) | Verification (ms) | Signer resident (MiB) |
| --- | --- | --- | --- |
| 0 | 3.45 (3.37 to 3.51) | 3.67 (3.60 to 3.74) | 17.0 |
| 32 | 3.38 (3.15 to 3.72) | 3.78 (3.46 to 3.93) | 17.0 |
| 1,024 | 3.42 (3.32 to 3.50) | 3.72 (3.57 to 3.92) | 17.0 |
| 16,384 | 4.23 (3.93 to 4.61) | 4.58 (4.47 to 4.81) | 18.0 |
| 65,536 | 7.31 (6.93 to 9.25) | 7.10 (6.98 to 7.19) | 22.5 |
| 262,144 | 26.9 (25.5 to 33.2) | 20.3 (19.4 to 20.8) | 40.6 |
| 1,048,576 | 125 (122 to 150) | 95.2 (92.5 to 97.3) | 113 |
<!-- end -->

## How it was measured

<!-- table machine -->
|  | Recorded with every case |
| --- | --- |
| Processor | Intel(R) Core(TM) Ultra 7 265K, 20 CPUs: performance cores 0-7, efficiency cores 8-19, governor `powersave` |
| Memory | 61 GiB |
| System | Ubuntu 26.04.1 LTS, Linux 7.0.0-48-generic, x86_64 |
| Toolchain | Lean (version 4.15.0, x86_64-unknown-linux-gnu, commit 11651562caae, Release); Lake version 5.0.0-1165156 (Lean version 4.15.0); cc (Ubuntu 15.2.0-16ubuntu1) 15.2.0; OpenSSL 3.5.5 27 Jan 2026; Python 3.14.4 |
| Build mode | lake build, release: leanc -O3 -DNDEBUG, digest.c and local_store.c with -std=c11 |
| Workers | one: each request runs on one thread of one process, the driver waits for the reply |
| Payload | context 5 bytes, document 32 bytes, unless the table says otherwise |
| Cache state | each process builds trees and stride-32 checkpoints on first use of a slot. The file cache is warm. Every path is real. |
<!-- end -->

- **Paths.** Every signature comes from `cylorRef` through its allocator:
  reserve, write the store, then sign. Every package comes from `publish`.
  The store is the [Linux test store](LOCAL.md): one image, written whole
  and synced on every commit.
- **Three timings per request, and a doubt.** `_ms` is request to reply.
  `_cpu_ms` is the processor time of the reference process. `_wait_ms` is
  the time that process, or the driver waiting for it, was ready and had no
  processor: what other work on the machine cost. The tables show
  processor time, or request to reply less the wait. `_doubt_ms` says how
  far off a sample may be, and a statistic leaves out a sample whose doubt
  is above one percent of its wall time. A doubt arises when the driver
  lost its processor inside the request, when the process and the driver
  both waited, or when the process was not asleep as its clock was read:
  another process's clock moves only at a tick while that process runs.
- **Pinning.** Each measured process runs on one performance core. The
  driver stays on the efficiency cores.
- **Checks on every case.** Each kept signature is verified by a separate
  `cylorRef offline` process, and a sample by the [Python model](model/cylor.py),
  which must return the same address. `sign-0x22` first reproduces the
  [published vector](../docs/cylor-xmss-spec.md) byte for byte. Histories are
  inspected and compared by the [Python history model](model/history.py).
  The integrated signer is checked separately by `make -C security check`
  and the [whole-slot comparison](SIGNER.md#compare-complete-slots-with-the-previous-signer).

### The fixture

One fixture exists: `jump` in the [driver](model/bench_reference.py). It
rewrites the store of a closed, disposable key so that a counter stands
further on, and refuses to move back. What it skips is the signatures at
the positions it passes and the slots they would have opened. Every
position it passes is burned and none is used twice. Each case's `facts`
list its jumps with both counts. What depends on it says `fixture`: rows
of the pause and restart tables, the last address of every profile above
`0x01`, and the last positions of the two tall trees. Nothing else does.

### What ran

Every case below used one build of the checkpointed signer (`69c2672`)
before integration with the optional parallel schedule. Each record holds
the binary's SHA-256. The recorded timings describe this earlier build. To
compare a new build on your machine, run
`make -C security bench-quick` to check the facts and compare timings.

<!-- table runs -->
| Case | Store | Started (UTC) | Minutes | Commit | Load average |
| --- | --- | --- | --- | --- | --- |
| `far-0x11` | ext4 | 2026-12-13 09:58 | 0.42 | `69c2672` | 16.41 |
| `far-0x12` | ext4 | 2026-12-13 09:59 | 0.82 | `69c2672` | 14.36 |
| `far-0x21` | ext4 | 2026-12-13 09:59 | 1.72 | `69c2672` | 11.00 |
| `far-0x22` | ext4 | 2026-12-13 10:01 | 4.03 | `69c2672` | 7.05 |
| `far-0x23` | ext4 | 2026-12-13 10:05 | 7.15 | `69c2672` | 9.44 |
| `far-0x30` | ext4 | 2026-12-13 10:12 | 3.50 | `69c2672` | 8.37 |
| `history-0x01` | ext4 | 2026-12-13 10:16 | 3.47 | `69c2672` | 5.63 |
| `history-0x01` | tmpfs | 2026-12-13 09:12 | 3.07 | `69c2672` | 6.03 |
| `history-0x22` | ext4 | 2026-12-13 10:19 | 3.34 | `69c2672` | 5.27 |
| `long-0x20` | tmpfs | 2026-12-13 09:11 | 74.8 | `69c2672` | 2.73 |
| `payload` | ext4 | 2026-12-13 10:23 | 0.22 | `69c2672` | 6.13 |
| `sign-0x00` | ext4 | 2026-12-13 09:13 | 0.92 | `69c2672` | 7.83 |
| `sign-0x01` | ext4 | 2026-12-13 09:14 | 1.23 | `69c2672` | 11.51 |
| `sign-0x01` | tmpfs | 2026-12-13 09:11 | 0.90 | `69c2672` | 2.73 |
| `sign-0x11` | ext4 | 2026-12-13 09:15 | 2.83 | `69c2672` | 15.43 |
| `sign-0x12` | ext4 | 2026-12-13 09:18 | 6.11 | `69c2672` | 16.41 |
| `sign-0x21` | ext4 | 2026-12-13 09:24 | 3.84 | `69c2672` | 21.79 |
| `sign-0x22` | ext4 | 2026-12-13 09:28 | 12.3 | `69c2672` | 26.08 |
| `sign-0x23` | ext4 | 2026-12-13 09:40 | 14.0 | `69c2672` | 15.77 |
| `sign-0x30` | ext4 | 2026-12-13 09:54 | 3.88 | `69c2672` | 10.18 |
| `tall-0x07-early` | ext4 | 2026-12-13 09:11 | 12.0 | `69c2672` | 2.18 |
| `tall-0x07-late` | ext4 | 2026-12-13 09:11 | 19.5 | `69c2672` | 2.18 |
| `tall-0x0b-early` | ext4 | 2026-12-13 09:11 | 205 | `69c2672` | 1.85 |
| `tall-0x0b-late` | ext4 | 2026-12-13 09:11 | 210 | `69c2672` | 1.85 |
| `unit` | none | 2026-12-13 09:11 | 1.70 | `69c2672` | 2.73 |
<!-- end -->

<!-- table built -->
| Tree height | Whole trees built |
| --- | --- |
| 10 | 910 |
| 16 | 4 |
| 20 | 4 |
<!-- end -->

## Run it again

```sh
make -C security bench                                       # the standard cases, about an hour
python3 -B security/model/bench_reference.py list            # every case and its size
python3 -B security/model/bench_reference.py run tall-0x07-early tall-0x07-late
python3 -B security/model/bench_reference.py run long-0x20 --store /dev/shm/cylor-bench
python3 -B security/model/bench_reference.py run tall-0x0b-early --cpu 6
```

Results go to `security/.build/bench/results`, one JSON file per case and
filesystem, with every raw sample. `--store` picks the directory, and so
the filesystem, of the disposable stores. `--cpu` picks the core.

A published set for the single-core series includes every case of
[What ran](#what-ran), from one commit, one build and one machine. Empty `security/bench/cases`, run each
case with `--out security/bench/cases`, then:

```sh
make -C security bench-report      # rewrites bench/summary.json and the tables above
```

It stops when a case is missing or when the cases are not one set.

## Data

| File | What it holds |
| --- | --- |
| [`bench/cases/`](bench/cases) | One record per case: machine, commit, parameters, facts, every raw sample. |
| [`bench/summary.json`](bench/summary.json) | Medians, quantiles, fits and unit costs, each block marked `measured`, `fixture` or `calculated`. Its `unmeasured` list is for the sizing guide. |
| [`bench/pauses.json`](bench/pauses.json) and [`bench/upper.json`](bench/upper.json) | The separate eight-mode comparison, with signatures checked against the serial replay. |
| [`bench/tall/`](bench/tall/) | One- and four-core measurements for heights 16 and 20, with complete public keys and signatures. |
| [`bench/quick.json`](bench/quick.json) | The facts and times of the quick check. |

## Not run

<!-- table skipped -->
| Not run | Why | What stands in |
| --- | --- | --- |
| a gapless run to the end of any root above 2^10 signatures | `0x11` alone needs 2^20 signatures and 1,023 rollovers, about three hours of processor time | `far-*` reaches the last address with the fixture; `long-0x20` signs 262,160 in a row |
| the upper rollover of `0x21`, `0x22`, `0x23` and `0x30` on the normal path | `0x22` reaches ordinal 4,194,304 after 2,047 bottom rollovers, over ten hours of processor time | `far-*` with the fixture; `long-0x20` reaches its own at ordinal 262,144 with no fixture |
| any other profile with trees of height 16 or 20: several to a slot (`0x08`, `0x0c`, ...) or below a root (`0x17`, `0x1b`, ...) | every slot costs each of its trees, about six minutes or over an hour apiece | `tall-0x07` and `tall-0x0b` build one whole tree each; `units` has the cost per tree |
| positions in the middle of a height-16 or height-20 tree | verification grows by a link per position and the signer repeats every 32 positions | `tall-*` signs the first and the last positions of the tree |
| histories above 512 records | the test store writes its whole image on every commit, so a run's time grows with the square | `history-*` fits the growth per committed row |
<!-- end -->

## Limits

<!-- table limits -->
| Limit | Why it stands |
| --- | --- |
| One machine, with other work on it while the cases ran. | `cpu` and `elapsed` leave out the time other work held the processor, and `waiting_share` says how much that was. What the other work did to caches and clock frequency stays in the numbers. The quick check shows how another machine compares. |
| One drive: ext4 on LVM on dm-crypt on NVMe. | `blocked` on ext4 is mostly this drive's sync, and no other drive was at hand. The tmpfs cases show the same requests with no drive. |
| The Linux test store, not the [service on PostgreSQL](POSTGRES.md) and not a protected signer. | [LOCAL.md](LOCAL.md) keeps it to small tests. Its whole-image writes say nothing about another store, so the cost of a long history here is the test store's. Making it faster would tell a user nothing about the store they run. |
| No timing is checked in CI. | Times depend on the machine and the cases take from minutes to hours. `make -C security check` builds the benchmark, tests the fixture and checks these tables against the recorded cases. |
<!-- end -->

## Not measured

<!-- table unmeasured -->
| Cost not measured | What the sizing guide can use |
| --- | --- |
| any other processor | scale by the ratios `make -C security bench-quick` prints |
| the [signing service on PostgreSQL 17](POSTGRES.md), a protected signer, or any store other than the test store | nothing here: the store's share of every time, and all history times and memory, are the test store's |
| profiles with trees of height 16 or 20 other than `0x07` and `0x0b` | calculated: slots built x trees per slot x `units.tree_s` of that height |
| histories above 512 records and the readers that hold them | calculated from the fits, for this test store only |
| several signers or verifiers at once | nothing here |
| documents above 1 MiB | the fit per kibibyte in `payload` |
| moving a signature or a package | the byte counts in `layout` and `history` |
| a cold file cache, and energy | nothing here |
<!-- end -->
