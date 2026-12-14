# Choose a Cylor v3 profile

**Start with `0x11`** (decimal `17` for [`cylorRef`](REFERENCE.md#line-protocol))
for 100 signatures a day for ten years. This assumes one persistent signer,
small documents, room for 18,517 bytes per detached signature and a queue
that can wait about 5.5 seconds every 1,024 positions. Allow longer at
startup or after interruption. These are capacity and resource choices.
They establish neither a security level nor production readiness.

Use the [sizing calculator](SIZING.md) to check your workload and limits
against all 256 profiles.

## Size the root

The examples use 365 days per year, **25% extra demand** for growth and
burned bottom reservations, and **one lost root child** where there is one.
Spare positions are what remains *after* both allowances. Positions and
wire bytes are exact. The rates and lifetimes are planning examples.

| Workload | Per day | Years | Profile | Depth × width | Positions | Needed | Spare | Key / signature (B) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Small | 2 | 1 | `0x01` | 1 × 1,024 | 1,024 | 913 | 111 | 265 / 9,161 |
| General | 100 | 10 | `0x11` | 2 × 1,024 | 1,048,576 | 457,274 | 591,302 | 265 / 18,517 |
| Long-lived | 250 | 30 | `0x12` | 2 × 2,048 | 4,194,304 | 3,423,923 | 770,381 | 397 / 18,649 |
| Shared | 10,000 | 10 | `0x21` | 3 × 1,024 | 1,073,741,824 | 46,673,576 | 1,027,068,248 | 265 / 27,873 |
| High volume | 300,000 | 10 | `0x22` | 3 × 2,048 | 8,589,934,592 | 1,372,944,304 | 7,216,990,288 | 397 / 28,137 |
| High volume, long life | 1,000,000 | 20 | `0x23` | 3 × 4,096 | 68,719,476,736 | 9,141,777,216 | 59,577,699,520 | 661 / 28,665 |

1. Add the rates of all plain calls and new publications across applications
   sharing the root. Multiply by the days in service to get demand `N`.
   Signing identical bytes again spends another position. Retransmitting a
   stored result or retrieving an exact committed retry spends none.
2. For depth `d` and width `b`, require `ceil(N × 125 / 100) + lost ≤ b^d`.
   Use `lost = 0` at depth one and `b^(d−1)` otherwise. An interruption
   after a bottom reservation burns one position. Failure after a parent
   reservation but before activation can skip **all** `b^k` positions
   below it for `k` remaining levels. Budget more for repeated failures.
3. Exclude profiles that break a hard limit. Keep untested limits separate.
   Take the first remaining fit in table order, the smallest detached
   signature of these six. If none fits, report that and consider a shorter
   key lifetime or measuring another profile. A missing timing cannot
   establish a fit.

**Shared demand.** For 60 plain signatures and 40 new publications a day,
`N = (60 + 40) × 3,650 = 365,000`. With `0x11`, allow 91,250 extra positions
and 1,024 more for the lost child. That leaves
`1,048,576 − 457,274 = 591,302` spare.

**Smallest root.** At 819 total signatures `0x01` still fits with the
margin. At 820 it needs 1,025 positions, so move to `0x11`.

**Plan a successor before the reserve runs out.** Track the next usable
ordinal including skips, across the whole [active branch](ALLOCATOR.md).
Allow time to generate a fresh independent key and distribute it through
an authenticated channel. With 30 days of lead time at 100/day, start
30 days before planned retirement or when `0x11` has
`3,000 × 1.25 + 1,024 = 4,774` positions left, whichever comes first.
Allow for bursts and skips. An active last child can sign after its parent fills.
Once exhausted, the root stays exhausted. Stop if freshness is uncertain.

## What one machine measured

[Benchmark](BENCHMARK.md#how-it-was-measured) of native Lean 4.15.0 on
one Intel Core Ultra 7 265K performance core, 32-byte documents, 5-byte
context, warm file cache and the [Linux test store](LOCAL.md). Times are
CPU medians except **elapsed**, which includes storage and pipe waits
and excludes scheduling delay. Steady signing and early/late offline
verification use the ext4 run. Early and late cover the first and last
sixteenths of bottom slots. Root generation and the first signature are
separate costs. Restart assumes a live bottom slot with space.

| Profile | Root / first / restart (s) | Sign CPU / elapsed (ms) | Verify early / late (ms) | Verify last (ms) | Peak signer / verifier (KiB) | Store (B) |
| --- | --- | --- | --- | --- | --- | --- |
| `0x01` | 5.52 / 5.46 / 5.48 | 3.40 / 15.0 | 3.75 / 7.20 | 7.11 (measured) | 17,596 / 17,380 | 417 |
| `0x11` | 5.54 / 10.9 / 5.51 | 4.30 / 16.9 | 7.46 / 10.8 | 14.3 (fixture) | 18,904 / 17,792 | 9,774 |
| `0x12` | 11.0 / 21.9 / 11.0 | 4.36 / 18.8 | 7.68 / 14.4 | 21.3 (fixture) | 19,664 / 17,836 | 10,038 |
| `0x21` | 5.66 / 16.6 / 5.50 | 5.39 / 18.8 | 11.9 / 15.2 | 21.3 (fixture) | 20,112 / 18,524 | 19,131 |
| `0x22` | 11.1 / 32.9 / 11.0 | 5.34 / 18.9 | 11.4 / 18.3 | 32.1 (fixture) | 20,944 / 18,484 | 19,527 |
| `0x23` | 22.1 / 66.0 / 21.8 | 5.22 / 17.6 | 11.4 / 24.8 | 52.6 (fixture) | 22,792 / 18,536 | 20,319 |

Peaks are the largest recorded resident sets for the signing run and
the separate offline verifiers. Store is the signer's persistent image after the
first signature. It stays fixed for plain signing. Keep the 64-byte
seed, documents and any saved signatures separately. For `0x01` the
benchmark pools ext4 and tmpfs outside steady and early/late timings.

## Allow for pauses

Intervals count positions from zero. At each positive multiple of `b`
below capacity, the signer replaces the bottom slot. At multiples of `b²`
it replaces both lower slots together. Counts assume the example's `N` uninterrupted
signatures. Of `floor((N−1)/b)` replacements, `floor((N−1)/b²)` include
the upper slot. Skips change when these occur.

| Profile | Bottom every / pause (s) | Upper every / pause (s, fixture) | Bottom only / upper counts |
| --- | --- | --- | --- |
| `0x01` | — | — | 0 / 0 |
| `0x11` | 1,024 / 5.46 | — | 356 / 0 |
| `0x12` | 2,048 / 10.9 | — | 1,336 / 0 |
| `0x21` | 1,024 / 5.58 | 1,048,576 / 16.4 | 35,610 / 34 |
| `0x22` | 2,048 / 11.0 | 4,194,304 / 33.0 | 534,406 / 261 |
| `0x23` | 4,096 / 22.0 | 16,777,216 / 65.7 | 1,781,791 / 435 |

[Bottom pauses](BENCHMARK.md#pauses) use two or three observations each.
A **fixture** jumps forward on a disposable key. Each upper pause is one
such request with the certifying slot uncached. An uninterrupted upper
rollover on these three profiles is unmeasured. Restart right at a boundary
can also cost more, e.g. 21.9 s at a bottom rollover on `0x22` in the fixture.
On `0x22`, ordinal 1,024 switches to an already cached block. The three
such switches at 1,024, 3,072 and 5,120 took a median of 5.64 ms.

**Check the rate separately.** At one million a day, `0x23` has 86.4 ms
between evenly spaced requests. Using elapsed medians (also 22.0 s
for this bottom pause), a rough signing budget is
`17.6 + 22,000 / 4,096 ≈ 23.0 ms` per request before upper pauses,
restarts or verification. A single 65.7 s pause could queue about 760
arrivals. This estimate from medians cannot certify sustained throughput
or a deadline. Test the actual payload, bursts and store. The separate
[PostgreSQL service benchmark](POSTGRES-BENCHMARK.md#service-sizing-runs)
covers one client on all six defaults. Use the
[service calculator](SIZING.md#size-the-postgresql-service) for those
measurements. Concurrent clients remain unmeasured.

## When to change width or depth

- **Go wider** from `0x11` to `0x12` for four times the positions and
  132 extra signature bytes. Pauses come half as often and last about
  twice as long. Wider slots cache more [checkpoints](BENCHMARK.md#disclosure-checkpoints)
  and take more links to verify near the end. Each cached disclosure
  takes at most 31 links to sign at either width.
- **Add a level** from `0x11` to `0x21` for 1,024 times the positions at
  the same width. Pay 9,356 more bytes per signature, another certificate
  in the store and another verification. For the long-lived example, a
  300-byte public key cap rules out `0x12` and selects `0x21`.
- **At equal capacity**, [compare the measured alternatives](BENCHMARK.md#equal-capacity).
  At 2^20, moving from `0x11` to `0x0b` cuts the signature to 9,801 bytes
  but takes 5,667 s to create the root. At 2^36, moving from `0x23` to
  `0x30` cuts a 22 s bottom pause to
  5.51 s but pauses every 512 positions and sends 37,229 bytes.
  The six defaults use every leaf of their height-10 trees. The 512-wide
  controls leave half unused and the taller trees have much longer setup.
  No [measured profile](BENCHMARK.md#what-it-shows) fits the general
  example under both 10,000 signature bytes and 60 s root setup.

## Reproduce the tables

[Version 3 §7](../docs/cylor-xmss-spec.md#7-capacity-cost-and-the-2048-example)
fixes the wire sizes. Here `g = b / 1,024` trees, descriptor `D = 64 + 132g`,
public key `69 + D` and detached signature `1 + 9,160d + (d−1)D`, all
in bytes. [Revision 2](../docs/cylor-xmss-history.md#costs-and-assurance)
adds 112 bytes per package and `64 + 4d` per skipped bridge entry.
[Compact transport](COMPACT.md#what-it-costs) requires held certificates.
Neither changes the detached sizes above.

```sh
make -C security defaults-check
python3 -B security/model/test_profile_defaults.py --tables
```

The [selection rule and examples](model/profile_defaults.py) expose
`recommend(demand, margin_percent=25, eligible=...)` for the calculator.
Pass the eligible profile bytes after checking limits. The result is a
profile byte or `None`. The [check](model/test_profile_defaults.py)
rebuilds every table from the [v3 model](model/cylor.py) and
[`profiles` in the benchmark summary](bench/summary.json).
`make -C security lean` checks the model against Lean for all 256 layouts.
`make -C security bench-check` checks the summary against the [raw cases](bench/cases).
