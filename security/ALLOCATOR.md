# One reservation per signing position

The [Lean authority](lean/Cylor/Authority.lean) implements the allocation rules in
[Cylor v3 §6](../docs/cylor-xmss-spec.md#6-state-rollover-and-failures). One instance
owns one trusted root and shape. All plain documents and applications use the
same instance. A call counts as soon as XMSS starts, even if no bytes reach a
caller. Replaying a saved certificate makes no call.

## Example

Suppose the active root certificate opens child 4 in a two-level tree.
The child has used positions 0 through 8.

| Event | Durable branch | Volatile work |
|---|---|---|
| Ready | `active 4 cert (next 9)` | None |
| Reserve | `active 4 cert (next 10)` | Permission to call once at (4, 9) |
| Invoke | Unchanged | Opaque result awaiting completion |
| Interrupt | Unchanged | Discarded, prior owner fenced |
| Recover | Unchanged | Ready to reserve (4, 10) if it exists |

An active parent stores the index of its child. Its own counter is already one
higher. If the child has positions left, the planner uses them even when the
parent has used its last position. When a parent reserves a new child, the
first write already skips that whole subtree. Only a successful activation can
install the child with its exact certificate and counter zero. The permission
to activate it disappears on interruption.

## What Lean proves

The [planner](lean/Cylor/Allocator.lean) operates on one branch. The proof
counts the depth-first traversal in two ways. Counting every parent gives a
unique order for all calls. Counting only bottom positions gives the document
ordinal, which `ordinal_fold` relates to the accumulator in §5. Neither count
needs to be persisted. An interrupted parent skips an interval in both orders.

The [trace theorems](lean/Cylor/Traces.lean) quantify over arbitrary finite
event lists, including rejected requests. The owner may change at any step.

| Result | Guarantee |
|---|---|
| `prior_commit`, `profile_once` | Every call from the initial state has an earlier durable reservation. No slot, block and physical leaf triple occurs twice, regardless of the input. |
| `lost_reservation`, `no_rereservation` | No later call or reservation can use a lost position or any descendant. |
| `counters_bounded`, `profile_ordinals` | Counters stay within their slots. Bottom calls have strictly increasing ordinals below capacity, including calls lost before delivery. |
| `live_final_child`, `profile_exhausted`, `terminal` | An active last child is usable. Exhaustion persists through recovery. At the largest profile the final ordinal is 2^384 − 1 and the terminal count is 2^384. |
| `stays_fenced`, `resend_cached`, `abandon_safe` | Earlier owners stay fenced. A resend preserves state. Losing a committed certificate during recovery can discard the child and preserve the trusted ancestor certificates. |

## What storage and the signer must supply

- Serialize transitions per root. Commit each reservation atomically and wait for
  durable acknowledgement before calling XMSS. Commit child activation with
  its certificate, address and counter together. A crash during a write must
  recover one whole outcome. Stop on uncertainty.
- Protect the root, branch and ownership generation from rollback. Recovery
  means a trusted check of the latest durable state under exclusive ownership.
  A missing certificate permits abandonment only with a provably current
  parent counter. Retire the root if its allocation boundary cannot be established.
- Fence stale workers before they can invoke XMSS or commit a result. The
  model checks an authenticated generation at each transition. The generation
  is local to the authority. A copied seed or a cloned worker outside this
  control defeats that assumption.

The [signing input proof](README.md#from-commands-to-an-honest-signer)
connects the calls to the framed bytes passed to XMSS. The log is a proof
observation. The signer still supplies opaque record bytes. The
[publication proofs](PUBLISHER.md) cover atomic history writes and exact
retries. A real backend still needs to enforce the storage assumptions.
The model provides no guarantee of progress under repeated failures.

## Reproduce the checks

Run `make -C security lean` from the repository root. The
[Python oracle](test_allocator.py) takes the Cartesian product of independent
choices at each position. A bottom slot has 2³ possible histories. A middle
slot has (1 + 8)², and the root has (1 + 81)² = 6,724. The shape (2, 2, 3)
is only a test fixture.

The [Lean driver](lean/CheckAllocator.lean) explores every prefix. At each
reservation it checks both interruption points, before and after invocation,
then continues from their common durable outcome. A mismatch identifies the
path starting at `R`, with `S` for a completed record and `X` for a lost one.
For example, `RX` loses the first root reservation and must next select root
position 1. Separate fixtures exercise real profile dimensions using synthetic
branches at the XMSS block boundary and the final address.
