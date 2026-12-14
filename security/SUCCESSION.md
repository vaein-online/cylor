# Moving the pilot to a new trusted root

Only the [application trustee T](DEPLOYMENT.md#where-the-copies-live) can
replace a pin. T can retire A before B exists. From that veto until a
reader confirms B, the reader accepts **no current traffic**. It can still
inspect its saved evidence under A. A [service handoff](POSTGRES.md#ownership-transfer)
keeps A and its counters. Replacing A starts a separate history.

This is application policy for the disposable [document pilot](PILOT.md).
It changes no v3 or revision 2 bytes. The [exercise](#repeat-the-decisions)
models T's decisions and checks real signatures offline. It authorizes no
deployment.

## Who authorizes what

Enrol T in person with the publisher, each reader and the independent
supervisor W. At witnessed creation compare the **entire 265-byte public
key** with T, S (the service host) and W. Check v3, profile `0x11`, the
XMSS identifier and the derived root identifier. Pin that first key A,
the exact application bytes `pilot` (hex `70696c6f74`), history revision 2,
detached context `batch` and each reader's identity and archive policy.
Keep T's permanent, ordered register outside S and its backups. T must
preserve a single current copy or a consistent set of copies.

T adds two entries in order for each transition. Both name the same
number (starting at 1), application, revision, context, full old key
and reason (`scheduled`, `exhausted`, `retired` or `compromise`).

1. **Veto** permanently retires A, with no successor field populated.
   Record the veto against the full key and root for **all** its uses.
   Mirror at W and follow [permanent retirement](DEPLOYMENT.md#permanent-retirement).
2. **Cutover** adds the full new key B. Witness creation as for A.
   Check a new service identity, a distinct valid pin and no prior use
   or retirement in T's inventory. Require a fresh independent seed
   under the [existing entropy assumption](DEPLOYMENT.md). T records
   this entry durably under W's closed gate. That event is the effective
   cutover. Record the observed time for operations. Ordering comes from
   T's register, never from a clock, package index or signer generation.

Only an identical entry confirmed in person against T's latest register
counts. A pre-distributed key, a root hash, possession of a token, a
signer announcement and even a valid signature by A cannot authorize B.
No signature, final head, cooperation or availability of A is required.

## When to start

Check [remaining capacity](DEFAULTS.md#size-the-root) at W before dispatch
and after each reservation outcome. Use the next usable physical ordinal
across the active branch, including skipped positions. For `0x11` subtract
it from 1,048,576. A full parent can still have a live last child.
Use zero remaining at exhaustion. Supply whole positions and round time
left up to whole days. Stop on missing or impossible counts and whenever
the state is uncertain.

Start preparation at the earlier of the lead time before planned retirement
and remaining capacity **at or below** the reserve. For lead time L days
and total daily demand D use `ceil(L × D × 1.25) + 1,024` here.
The 25% covers growth and lost bottom reservations. A parent reservation
lost before child activation can cost a further 1,024 positions. Count
every plain call and new publication across applications, including
re-signing the same bytes. An exact committed retry costs zero.

| Plan | Lead | Plain + new publications per day | Reserve |
|---|---:|---:|---:|
| Shared example | 30 days | 60 + 40 | 3,000 + 750 + 1,024 = 4,774 |
| Pilot, ten batches per day | 3 days | 10 + 30 | 120 + 30 + 1,024 = 1,174 |

Allow more for bursts, further interruptions or slower distribution.
Recalculate before raising demand. The [allocator](ALLOCATOR.md)
uses the active child first. With two whole children remaining, a
parent burn without activation drops capacity from 2,048 to 1,024 in
one step, crossing the trigger. The reserve gives no guarantee.

## Scheduled and emergency changes

**Scheduled.** W records preparation, supervises B's creation in a fresh
directory with its own sockets, dedicated database and journal binding,
and withholds client access. Use the [pilot setup and admission checks](DEPLOYMENT.md#operator-checklist)
for B, including the same archive budget. Keep the two roots' state
separate even on one primary. Creation starts a live service, so W must
block B's clients from the start. T distributes the proposed pin in person
and records receipts. Only A remains eligible during preparation. At
the deadline or an earlier agreed boundary, W closes admission, drains
A, checks the last confirmed exports and records any uncertainty. T vetoes
A. If capacity runs out first, **stop immediately** and use the exhausted
veto even if B is still in transit. Queue new work. Never reset A, extend
the deadline or use the preview. The pilot stops even live retrieval
through A after veto. Retain already exported results.

**Emergency.** On suspected seed exposure, permanent loss of the signer
or irrecoverable doubt about its state, W and readers stop immediately.
Quarantine pending replies. T records the veto even without S. A missing
confirmation keeps admission closed. Isolate the old installation and
resolve any threat to T, W, the new environment or seed generation before
creating B. A possibly exposed seed stays suspect after cleanup. Use
the same witnessed creation and cutover as above. The pilot allows a
day for replacement. Missing that target fails the trial and grants no
exception. For recoverable uncertainty stay stopped and apply the
[recovery checklist](DEPLOYMENT.md#operator-checklist) before deciding
whether permanent retirement is necessary.

**Both paths.** Confirm the effective entry with T, the publisher, W
and each reader. Under W's gate, provision and check B's two archive
readers at genesis with new credentials. W checks the socket and installation against B
before permitting traffic. Hold back a delayed reader until it catches up.
Never carry a pending call, retry identifier or continuity claim across
the boundary. Reconcile uncertain inputs separately before deciding to
publish them anew.

## Reader decisions

At each admission and reopening, under W's serialized gate, compare with
T's current register directly. Require continuous supervision through
use. Without a fresh, consistent answer stop, including while offline.
Compare from the independently enrolled initial pin. Validate every
entry, consecutive pair number, scope, reason, previous key and unused
successor. Check the whole local log is an exact prefix. Any contradictory
authority stops use pending resolution with T. Do not pick a winner by
arrival order or discard the local evidence.

| Observation | Durable action | Pin eligible for new traffic |
|---|---|---|
| Local log equals T at enrolment or an effective cutover | None | Current full key only |
| Local log behind T, including a restored copy | None until confirmation | None |
| Confirm T's latest veto | Append all missing entries atomically | None |
| Confirm T's latest cutover | Append all missing entries atomically | Only the final key after commit and archive checks |
| Confirm the same latest entry again | Duplicate, no change | Same as before |
| Offer differs from T's latest entry, or T absent, malformed, stale or conflicting | Refuse without changing pins or archives | Recheck with T before use |

Keep the log per reader outside the service. Flush before acknowledging.
Derive the selected pin from the committed log. A reader missing A → B
and B → C installs both pairs together and never enables B. Retain the
old pins and vetoes permanently. Never recreate a missing log as a new
enrolment. Reconcile loss with T and the independently saved evidence.
If a write or acknowledgement is uncertain, reopen and compare again.
A crash before commit can leave the old log intact. It cannot make A
eligible against the newer register. A committed but unacknowledged
delivery needs only duplicate confirmation.

Keep separate archives by reader, exact scope and full key. A pin
decision never changes an archive. Until the expected archive is ready
with its checkpoint checked, hold admission. Start a new one only at
first provisioning. Reopen the existing one on a retry. Neither a lost
archive nor a bad signature permits fallback to an older key.

## What survives

Retain [the pilot exports](DEPLOYMENT.md#where-the-copies-live) with
their original pins, including documents, signatures, packages, skip
entries, checkpoints, adoptions, gaps and conflicts. Keep a reader's
verified prefix exactly as recorded. Replay separately for an audit.
Under B compute [its own genesis](../docs/cylor-xmss-history.md#construction-and-wire-format)
from B's root identifier and `pilot`. Start at count zero, last ordinal
−1, no gaps or adoption. Publish at logical index 0 even if a detached
summary has already spent physical position 0.

- With A offline, use the [original verifier](CLIENT.md#calls) on saved
  bytes. Check the exact detached context, document and signature, or
  inspect packages and compare endpoints with the required bridge under
  A. A checked bridge authenticates claims and leaves skipped signatures
  unchecked. Comparing A and B under either pin is inconclusive. T's
  decision cannot combine prefixes, prove a fork or authenticate a final
  publication by A.
- For ordinary retirement, earlier authenticated receipts retain their
  original assurance under the existing [signer assumptions](ASSURANCE.md).
  Verification alone establishes neither delivery nor signing time.
  Missing exports leave the end of A's history unknown.
- If the seed may have escaped, keep the mathematical verification result
  but flag A's origin and time as uncertain, even for apparently early
  indexes. A seed holder can generate other valid records. A separately
  trusted receipt can establish which exact bytes were held by its
  observation time. Rely on prior origin only where independent evidence
  places an authenticated receipt before the earliest possible compromise
  and the original trust assumptions held then. Discovery time alone
  supplies no such bound. Apply later incident findings to archived roots
  too. The pilot has no [trusted timestamp service](https://www.rfc-editor.org/rfc/rfc3161.html#appendix-B).

## Repeat the decisions

From the repository root with Python 3.10+ and SQLite, run

```sh
make -C security succession-check
```

The [decision model](model/succession.py) takes a fresh independent
`Register` as input. Pass `None` for unknown authority. This is the
existing trust assumption about T. SQLite cannot detect rollback of
both T and a reader. The [eight tests](model/test_succession.py) target
reference `e497019`.
They use stand-in pins for decisions and two disposable Python publishers
for offline replay. Expect the following results.

| Fixture | Expected result |
|---|---|
| Four days left, 1,175 → 1,174 or child loss at 2,048 → 1,024 | Continue, then prepare. At three days prepare even with a full root. Stop at zero days or positions, on missing inputs or on impossible capacity. |
| Scheduled A → B | Preview refused. Install B once. Duplicate leaves B intact. Wrong enrolment or reader fails reopening. |
| Compromise, permanent retirement or early exhaustion | Veto survives reopening without B. No authority or a preview leaves it stopped. T can then install B. |
| Wrong application, context, revision, sequence, old key, successor, reason, key layout, missing veto or missing authority | Refuse, log unchanged. |
| Delayed at A when C is current | No eligible pin. Refuse stale B. Install through C together. |
| Truncation, rival successor or proposed return to A | Refuse, preserve B on disk, stop on conflicting register. |
| Child process exits immediately before SQLite commit or after commit before acknowledgement | Reopen at A with no eligible pin, or at B with duplicate retry. No partial pair. |
| One signed batch and the start of the next, scheduled and compromise replays | Old count 3, prefixes 3 and 1, second gap [1, 2). Detached check at (0, 0). B links its own index 0. Cross-root comparisons are `inconclusive`. |

The interruption test exercises process exit on local storage. The
[pilot](PILOT.md) exercises these decisions
with the service. Neither exercise establishes physical flushes, trustee
integrity or the time of a compromise.
