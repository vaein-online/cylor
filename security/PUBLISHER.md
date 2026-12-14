# Atomic history publication

The [Lean publisher](lean/Cylor/Publisher.lean) implements
[history revision 2](../docs/cylor-xmss-history.md#publication-and-restart).
Fix one `Config` for the entire run. It contains the trusted v3 profile,
64-byte root identifier and SHA3-512 function. Start at `Publisher.initial`.
Plain signing and every application share one [allocator](ALLOCATOR.md).
Each exact application byte string selects its own sequence of rows.

## When delivery fails

Suppose application A has committed through index 3. It requests index 4
and reserves physical position 17. The caller loses contact during the write.
Both outcomes stop the publisher. After exclusive recovery, read A's index 4.

| Durable outcome | Read result | Next request for A, index 4 |
|---|---|---|
| Write rolled back | Missing | Can use a fresh position. Position 17 stays spent. |
| Write committed | Original package and skip entry | The original document returns the stored package, even if 17 was the last position. |

A retry uses the saved preceding commitment, even after A advances further.
If the retry document has a different digest, the publisher returns
`conflict`. Retain the exact original document separately, including any
randomization bytes. The archive holds no document copy.

## Executing the transitions

`step cfg state command` returns the next state and a report. The signer
keeps the state and internal observations private. A client sees the
delivered bytes or the outcome of its request. Only the active branch
(`phase.stored`) and the archive (`book`) survive interruption.

1. Submit a plain request or a publication with its application, index
   and document. Plain contexts beginning with the framed marker and
   either history message label are reserved, even with a malformed suffix.
   A saved row takes priority over allocation. A fresh publication must
   name exactly the next application index within the profile capacity.
2. For a fresh request, commit the planner's reservation before calling
   the primitive. Only an acknowledged reservation exposes a `pending`
   call. Supply the signer's opaque record to `invoke`. This consumes the
   call permission and withholds the record.
3. For a parent, `finish` installs the child with its certificate. Submit
   again to continue. An interruption before activation burns the subtree.
   For a plain bottom call, `finish` returns the v3 signature.
4. For a history bottom call, `finish` atomically appends one row containing
   the package, skip entry and new commitment. The latest row determines
   the head. After acknowledgement, `deliver` retrieves the stored package.
   An interruption before the append leaves the old head intact.

For each write, the environment supplies `acknowledged`, `uncertain false`
(old durable state) or `uncertain true` (new durable state). The Boolean
models what storage actually did. Both uncertain cases report `stopped`.
Only `restart` resumes work. A reservation that never reached storage
permits no call and consumes no position.

## What Lean proves

The [trace proofs](lean/Cylor/Publication.lean) apply to arbitrary finite
command streams on a single serialized authority, including refused commands.

- `contiguous` gives exactly the indices from zero to the application count
  minus one. `increasing` orders their physical ordinals. `global_order`
  places new commits above all earlier commits across applications.
- `permanent` and `committed_unique` preserve the entire row at a key
  through every continuation. `published_only_after_commit` requires a
  durable row before any package reply.
- `restart_exact` starts with a signed job whose write persisted. After
  any intervening commands and restart, read returns the original pair and
  retry returns the original package. Both leave the state unchanged and
  make no signing call.
- Exact retries need only a fixed deterministic hash. For a different
  document, `retry_binding` gives rejection or two distinct framed inputs
  with equal hashes via [document binding](lean/Cylor/History.lean).
  Ruling out the second case requires a hash assumption. Row uniqueness
  and address order hold even for a colliding hash.
- [`trace`](lean/Cylor/PublisherTrace.lean) shows the XMSS calls of a run
  are an allocator trace, so the v3 signer proofs apply to it. `on_chain`
  proves that every history statement entering XMSS names an index up to
  the next free one and the commitment the committed rows give at that index.
  [Readers rely on this](ACCEPTED.md#the-four-causes). A lost signing
  result still counts as an entry.
- `ledger_entered` proves the converse. Every committed row names the
  address and the document digest of an entry of that log, made under the
  context for the row's index and the commitment of the rows below it.
  It concerns the entry alone. A row's signature is the profile byte,
  the parent certificates installed earlier and the bottom record the
  caller supplied as the result of that call. The model checks none of
  those records.
- A signature can be lost before its commit. A later submission for the
  same index then signs again at a new address. The log holds two entries
  for that index and the row records the second.
  [What a reader holding the first can conclude](ACCEPTED.md#what-does-not-follow).

## When a digest call fails

For the [native publisher](HISTORY.md#what-one-request-does), fix the
root, application and inputs. Each SHA3-512 call either fails or gives
the deterministic digest. [Lean proves](lean/Cylor/SigningFailure.lean)
that each of two computations fails as a whole or returns its exact
deterministic result.

- `admitM` uses the same view of the ledger. It returns the same stored
  package, conflict, refusal or signing request. A failed genesis hash or
  retry digest gives no decision.
- `rowM` takes the same signature and address. It returns the same entire
  row, including the document digest and new commitment. Failure of
  either hash yields no row to append.

Each has a `_failing` theorem for failure by input, a `_throwing` theorem
for stateful providers including `IO`, and a `_failAt` theorem. Failing
call `n` from zero fails the computation exactly when the run without
failures makes more than `n` calls. Otherwise the value and count agree.

Admission precedes reservation. By the time the publisher hashes the
row, the [signer](SIGNER.md#when-a-digest-call-fails) has already given
it a signature internally. On error the host must withhold the package
and close. The store must preserve the spent position and the ledger
must return the latest committed rows after restart. These are separate
[storage obligations](HISTORY.md#what-you-write).

## Compare with SQLite

Run `make -C security lean` from the repository root. The
[Python test](model/test_publisher.py) runs the [SQLite publisher](model/history_store.py)
and sends [Lean](lean/CheckPublisher.lean) the commands, opaque child and
bottom records and SHA3-512 results keyed by full input frames. Lean
constructs the contexts, frames, signatures and rows. The test compares
reports, active counters and certificates, and every published column
after each of 1,612 steps. It checks observed calls against actual XMSS
invocations and tests the comparator with truncated output and stored bytes.

Profile `0x10` interleaves two applications and plain signing. A SQLite
trigger rolls back a reservation. Interrupted writes on both sides of the
publication commit model uncertainty. A separate case interrupts delivery
after acknowledgement. Profile `0x00` interrupts 511 reservations, publishes
at the last position, then checks exhaustion, recovery and retries.

Lean models an atomic update to a branch or a sequence of rows. SQLite
uses separate transactions, exclusive local locking and a unique key.
The test closes and reopens the database at interruptions and caches
deterministic XMSS key trees to reduce setup time. It cannot establish
power-loss durability. The proofs assume intact records, trusted signing
results, serialized ownership and recovery of the latest durable state.
A backend must fence stale owners and prevent rollback or cloning.
Neither delivery nor eventual progress is guaranteed.
