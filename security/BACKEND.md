# Protected state for the Lean signer

The [executable contract](lean/Cylor/Backend.lean) wraps the [publisher](PUBLISHER.md)
for one root and one provisioned reader. The first target is a separately
administered Lean service with one durable PostgreSQL 17 primary. See the [storage requirements](#who-can-sign).
The [contract suite](lean/BackendTests.lean) runs in simulation and on
[the service with PostgreSQL 17](POSTGRES.md).
[Recovery on the target](RECOVERY.md) covers process kills, ownership
changes and two physical database restores.

## Who can sign

A client may be restored, cloned or disconnected. Clients submit whole plain
or publication requests, retrieve committed pairs and present records for
reader verification. A clone with current credentials can request more work.
All copies share **one allocator per root**, across all applications and
plain signing. Revocation requires changing the authenticated owner generation.

Keep the following outside client snapshots and client administration.

- The service creates the fresh 64-byte seed and retains it in signer-only
  storage. Only the one supervised Lean signer may load it. Keep derived
  secrets, signing code in execution, live memory, caches, dumps and backups
  under the same control. Prohibit process forks, VM cloning and restoration
  of live continuations. Expose no seed, leaf key, raw XMSS call or transferable
  reservation. Keep the seed out of PostgreSQL and logs.
- The operator controls provisioning, signer startup, seed access, primary
  selection, owner credentials, recovery authorization and permanent retirement.
  Prevent a client or a restored database from granting itself these powers.
- The primary owns the state below, including its WAL and storage. Clients
  cannot write tables, promote a replica, restore a backup or replace reader
  state. The service authenticates the reader separately and restricts access
  to its pinned scope. In the contract every operation also passes through
  the current service owner.

| Durable object | Fields and invariant |
|---|---|
| Root | Exact v3 public key, profile, root identifier, history revision, service identity, owner principal and generation, state version. Recompute and check the binding to the protected seed on opening. |
| Active branch | Each active prefix, next position in `0…width` and exact certificate opening each non-root slot. A parent with child `i` has next position `i+1`. |
| Publication archive | Immutable unique `(root, exact app bytes, k)` rows with preceding and resulting commitments, address, document digest, exact package and skip entry. The last row determines the head. An empty application starts at genesis. |
| Reader | Unique reader identity bound to the trusted key/root, exact app, revision and archive policy. One version covers the entire checkpoint and retained evidence. |

Use explicit, exclusive creation. Never initialize an existing identity on
open failure. Pin binary values without text normalization. Use a surrogate
application key with exact byte comparison under the root lock to avoid
indexing arbitrary-length contexts. Store U384 indices as 48 big-endian bytes.
Use checked integers for slot counters, and exact nonnegative integers for
counts (including `2^384`), ordinals, versions and generations. Never wrap.
Declare supported input sizes and reject unsupported requests before reserving.
[PostgreSQL field and index limits](https://www.postgresql.org/docs/17/limits.html)
do not change the wire encodings.

## Serialize the actual call

One service gate per root admits a single operation through reservation,
XMSS entry, return, activation or publication, and release of any result.
Include reader updates and administrative transitions in that order. Authenticate
the principal and generation on admission and bind them to the private operation.
No client selects a generation, supplies a record to finish or chooses a write
outcome. The dispatcher alone continues the current operation, synchronously,
without callbacks from another worker.

Use logged tables, `fsync=on`, `full_page_writes=on`, `synchronous_commit=on`
at every commit and [storage that honors flushes](https://www.postgresql.org/docs/17/wal-reliability.html).
Require [local WAL flush](https://www.postgresql.org/docs/17/runtime-config-wal.html#GUC-SYNCHRONOUS-COMMIT)
before acknowledging. In each transaction lock the root row with
`SELECT ... FOR UPDATE`, reread and match the identity, expected owner,
generation and state version, then check the affected branch, application
head or reader version. Require exactly the intended rows to change and
increment the state version atomically. A mismatch on an internal write
stops the operation. A [row lock](https://www.postgresql.org/docs/17/explicit-locking.html#LOCKING-ROWS)
ends with its transaction. **The service keeps the gate across commits.**

| Private boundary | Acknowledged result | Interruption or refusal |
|---|---|---|
| `submit` | Check lengths, reserved history labels and saved rows first. For new work require the next application index. Commit `Plan.burn`, including any rollover, in its own transaction. Only then report `reserved address` internally. | Invalid requests give `refused`. No position gives `exhausted`. A committed burn survives even if the reply is lost. |
| `enter` | Under the same gate consume the single volatile permission from `Publisher.pending`. Start XMSS on that exact child or document call. Count `invoked` at entry even if the primitive never returns. | Missing permission, duplicate entry or stale owner gives `refused` with **zero** calls. Failure during signing interrupts the job. Never retry the primitive on its leaf. |
| `returned` | Hold the opaque result privately (`withheld`). | Interruption loses the result. The stored branch still contains the burn. |
| Parent `finish` | Atomically install the exact signed certificate, child prefix and zero counter. After `activated`, continue the job down the branch. Use a live final child even if its parent is exhausted. | Without installation the entire reserved subtree is spent. Never regenerate a certificate by signing again. |
| Plain `finish` | Release the profile byte, active certificates and message record. No application write. | Loss after reservation costs a position. A new plain request uses a fresh position. |
| History `finish`, then `deliver` | Append the whole row and advance the head in one transaction. Only `committed` permits delivery from that row as `published`. | No append leaves the old logical head and burns the position. No unpublished bytes leave the signer. |
| `read` or repeat `submit` | Read returns the exact pair or missing. Before allocation, hash the retry document using the **saved** predecessor. Matching digest returns the stored package, even after later publications or exhaustion. | A mismatch gives `conflict`. Neither path signs. Keep the exact document, including randomization, separately. |

A successful reservation **commit** spends the position. Its **acknowledgement**
allows the service to enter XMSS once. For every write, including handoff,
restart and checkpoint changes, the old or new state must survive intact.
Lost acknowledgement gives `stopped` in **both** cases. The Boolean in
`Write.uncertain` is visible only to the test environment. Interrupt on
persistence errors, loss of ownership or inability to verify the primary.
Discard pending calls and results. Resolve outstanding transactions before
reopening. Never infer success from a timeout or automatically repeat a write.

## Handoff and recovery

1. Only an authorized supervisor can request handoff against the current
   owner. Stop new admission and drain. A reservation, active call, held
   result or pending delivery gives `busy`. Finish under the old generation
   or interrupt and recover. When idle, durably change principal and increment
   generation. Revoke old credentials and enable only credentials bound to
   the acknowledged generation. Recheck queued requests. A stale handoff,
   call, completion or delivery is refused.
2. On startup or interruption start closed. Before replacing a signer,
   independently confirm the old execution is terminated and cannot restart
   with key access. Require exclusive control of the current primary and
   [fence any old primary](https://www.postgresql.org/docs/17/warm-standby-failover.html).
   Disable automatic takeover. A lease expiry, broken connection or rejected
   SQL update cannot stop an isolated worker holding a seed. Closing admission
   locally gives no evidence that a remote process stopped. If it might
   still run, stay offline and count any calls it makes against the old
   generation. A copied seed defeats exclusion even after retirement.
   Treat such a root as compromised.
3. Require all four `Evidence` facts from trusted supervision. Confirm signer
   exclusion, primary exclusion, identity and policy matches, and freshness
   of the **whole** durable state. For ordinary crash recovery require the
   same uninterrupted storage lineage and completed WAL recovery. Reconcile
   the durable owner even if handoff was ambiguous. Load only the branch,
   archive and reader state. Commit a fresh generation for that owner before
   returning `owner`. A lost acknowledgement requires another recovery.
4. A [restored primary](https://www.postgresql.org/docs/17/continuous-archiving.html)
   may be internally consistent and missing the last burn. Require independent
   evidence identifying the latest committed boundary and matching contents.
   The first target keeps one witness outside the database: the signer
   directory records the highest state version that was acknowledged, and
   the service refuses a database behind it. That record lives with the
   seed and cannot see both rolled back together. A backup, seed,
   database version inside the restore, signed head or blockchain cannot
   establish freshness alone. Rollback of the entire trust domain is outside
   the guarantee.

**While freshness is unknown**, refuse reservation, XMSS entry, completion,
activation, publication, delivery, retry, authoritative reads, reader loads
and updates, continuity claims, handoff and reset. Offline verification of
already held bytes remains possible. Missing or inconsistent authoritative
data also keeps this target stopped. If the allocation boundary cannot be
established, permanently retire the root, disable seed access and prevent
reprovisioning it through operator controls outside the restored store.
Provision any replacement with a new independent key.

## Reader transactions

The trusted verifier applies the [revision 2 reader rules](../docs/cylor-xmss-history.md#reader-rules)
to a loaded version. Clients cannot propose a head or assert a verdict.
`load` checks every pin. Under the gate, `save` compares that same key and
expected version. A pin mismatch gives `refused`. A stale writer gets
`staleVersion` and must reload and reverify. A successful write returns
`saved` with the next version.

- Only linked, bridged and explicitly adopted records can advance. Persist
  count, commitment, last physical ordinal, latest signed package and document,
  adopted start, skipped half-open ranges and retained records atomically.
  Archive mode retains all checked records. Compact mode retains the latest
  and preserves adoption and gaps. A later link cannot erase a gap. The
  verified prefix ends at the first gap, or at zero after adoption. With
  `requireFull`, refuse any update leaving that prefix below the count.
- Append verified conflicts with both signed records and any necessary bridge
  under the same version check, preserving head and coverage. Other rejected
  verdicts do no write. After uncertainty, reload the complete committed
  version before making any trusted claim.

## Evidence and reproduction

| Lean result | Obligation at the service boundary |
|---|---|
| [Allocator](lean/Cylor/Traces.lean) `prior_commit`, `profile_once`, `lost_reservation`, `stays_fenced` | Supply one serialized current branch and exclude stale execution. Map each actual entry, including failed calls, to one acknowledged reservation. |
| [Signing](lean/Cylor/SigningInputs.lean) `physical_once`, `framing`, `packed` and [trace](lean/Cylor/SigningTrace.lean) `reserved_request` | Derive the slot, block, leaf and framed input from the reserved call and trusted material. Never let a worker substitute an address or message. |
| [Publisher](lean/Cylor/Publisher.lean) `pending_iff`, `reservation_outcomes`, `atomic_commit` and [publication](lean/Cylor/Publication.lean) `committed_unique`, `restart_exact`, `retry_binding` | Implement atomic writes, truthful acknowledgements and exact recovery. Distinguishing different retry documents assumes hash collision resistance. |
| [Backend](lean/Cylor/Backend.lean) `entry_authorized`, `stale_refused`, `stopped_refused`, `retired_terminal` | Authenticate owners, protect the gate and supply truthful recovery facts. The [service proofs](POSTGRES.md#what-the-proof-covers) carry these results to the executable decisions at the ports. They cannot exclude an independent seed holder. |
| [History](lean/Cylor/History.lean) `history_binding` | Preserve checkpoint coverage independently of commitment equality. Reader writes here test persistence of trusted decisions. Signature and bridge verification are separate obligations. |

To compare a run with the [allocator events](lean/Cylor/Authority.lean),
count every durable burn as a reserve, even on lost acknowledgement. A
rolled-back reserve contributes no event. Count `enter` as the invocation,
using an opaque placeholder if the call never returns. Only a durable
activation projects to a parent finish. A bottom finish leaves the burn
unchanged. Project a lost acknowledgement as an interrupt **after** any
persisted change. A clean handoff closes one epoch and recovers into another.
While stopped there is no usable epoch, even if the durable generation has
yet to advance. The publisher models the separate application append and
delivery. [ServiceReplay](lean/Cylor/ServiceReplay.lean) proves the
publisher program's path through `Backend.step` for a request.
[ServiceSigning](lean/Cylor/ServiceSigning.lean) covers individual
transaction boundaries and the continuation after activation. The
physical storage and IO remain obligations of the implementation.

Run `make -C security backend` or the full `make -C security check`.
[CheckBackend](lean/CheckBackend.lean) uses a toy digest, opaque records and
simulated failures. It also injects a stale worker entry while leaving the
refused reply and database outcome unchanged. The trace check must reject it.

`make -C security postgres` runs the same suite on the service and a
disposable PostgreSQL 17 primary. [What its checks show](POSTGRES.md#what-the-checks-show)
lists the real parts, the injected ones and the reports that the driver
writes itself. The PostgreSQL server, libpq, the file system and the Lean
runtime are used as they are: verifying them is another project than
this contract. The rest of this section is what such a driver has to do.

For the real target, import `BackendTests` and call `BackendTests.suite start`.
For each scenario `start profile archive` provisions a disposable fresh root,
owner `first`, and reader for `app`. Supply independent SHA3-512, the durable
branch, the private record at return, and teardown. Drive whole service calls
with test-only barriers at each event. Inject the requested storage outcome
and collect **actual** primitive entries since the last barrier independently
of replies. Exercise synthetic reader decisions at the verifier/storage
boundary. Never expose these hooks through the client API. Report real
power loss, fencing and restore evidence separately from injected outcomes.
