# What the Cylor reference establishes

**Research only. Use disposable seeds.** The [v3 verifier](../docs/cylor-xmss-spec.md#8-security-properties-and-limits)
authenticates a document under a key you already trust. A [revision 2 reader](../docs/cylor-xmss-history.md#reader-rules)
can also report which signatures it checked. Neither result can tell a
recovering signer which positions are safe to use.

## Evidence by requirement

The [Lean audit](lean/ProofAudit.lean) checks the theorems named below.
They describe the Lean definitions under their hypotheses. The last column
identifies checks on real implementations and the conditions users supply.

| Requirement | Proved in Lean | Tested or assumed |
|---|---|---|
| SHA-512 and SHA3-512 | [`verify_throwing`](lean/Cylor/Failure.lean) and [related proofs](README.md#what-the-executable-trusts) give an error or the deterministic result when each digest call fails or answers correctly. | [Two OpenSSL calls](lean/crypto/digest.c) check status and length. Lean implements HMAC and HKDF. A wrong 64-byte answer can change a verdict. |
| Key setup and XMSS | [`setup_select`, `setup_disclosure`](SETUP.md#proofs-and-working-set) bind the block, leaf and chain endpoint. [`Xmss.verify_honest`](lean/Cylor/Xmss.lean) proves that encoded signatures from matching reservations on generated blocks verify on the same input at all v3 heights. | [Lean, Python and C](XMSS.md#reproduce-the-comparisons) agree on fixtures. Full trees at height 10, individual paths at 16 and 20. |
| Honest signature release | [`Instance.verify_release` and `verify_run`](lean/Cylor/HonestRelease.lean) prove that the detached bytes verify under the original key, context and document at the exact reserved address for every v3 profile. | The host supplies [honest framed returns](SIGNER.md#how-cached-certificates-verify) from one root and recovers the current branch. The publisher still verifies before append. |
| Parsing and offline verification | [`Codec.decode_iff`](lean/Cylor/Codec.lean) and [`foldBridge_iff`](lean/Cylor/HistoryRecords.lean) enforce canonical bytes. [`verify_iff`, `verify_authentic`](lean/Cylor/Verify.lean) connect acceptance to the typed verifier and an exact call at that address or a located XMSS forgery. | Pin the full key independently. The [corpus](VERIFY.md#what-the-comparison-with-python-covers) checks the public vector, malformed records and substitutions. |
| At most one invocation per physical leaf | [`reserved_by_ack`, `observed`](lean/Cylor/Signer.lean) and [`machine_log`](lean/Cylor/SigningKeys.lean) connect requested calls and their inputs to [`physical_once`](lean/Cylor/SigningInputs.lean). Interrupted calls count. | One authority must enforce durable reservations. An uncommitted activation costs the subtree. Reuse the exact [stored certificates](SIGNER.md#what-lean-proves) after a committed activation. |
| Publication and retries | [`publish_order`](lean/Cylor/PublisherEffects.lean) requires verification before append and acknowledgement before returning a new package. [`committed_unique`, `restart_exact`](lean/Cylor/Publication.lean) preserve one row per application index and exact retries. | [Lost replies](LOCAL.md) cost no new call on a committed retry. Changed documents conflict unless their framed digests collide. Plain signing has no retry cache. |
| Comparing histories | [`bridged`](lean/Cylor/Bridge.lean) proves ordered continuity to the signed predecessor. [`compare_swap`, `evidence_replay`](lean/Cylor/Comparison.lean) preserve verdicts and replay conflicts. | [Compare both signed records](README.md#comparing-signed-histories) under one key and application. Missing evidence can leave the result inconclusive. Agreement conveys no audit coverage. |
| Complete audit | [`Represents.complete_iff`, `incomplete_stays`](lean/Cylor/Coverage.lean) require every signature in order from genesis. [`receive_order`, `resume_unconfirmed`](lean/Cylor/ReaderEffects.lean) require confirmation before advancing and cover both uncertain write outcomes. | Resume the latest intact checkpoint. Bridging or adopting leaves a permanent gap in that reader’s coverage. [Replay from genesis](READER.md) for a full audit. |
| Service and recovery | [`request_path`](lean/Cylor/ServiceReplay.lean) relates one session’s publisher requests to backend steps. [`save_step`, `recover_step`, `retired_terminal`](lean/Cylor/ServiceTransactions.lean) cover checkpoints, recovery and retirement at the storage interface. | [PostgreSQL tests](POSTGRES.md#what-the-checks-show) exercise SQL, libpq, sockets and file writes. The [local store](LOCAL.md) permits rollback. Both depend on exclusive access and durable writes. |
| Authentication and history together | [`endpoint_verified`, `pinned`](lean/Cylor/Packages.lean) apply v3 authentication to real packages. [`published`, `published_entries`](lean/Cylor/Accepted.lean) relate the reader’s claims to the publisher’s log and ledger. | Claims incorporated into the history below each accepted record match the ledger unless an accepted record contains an XMSS forgery or two step frames collide. A skip still supplies no signature. The [newest record](ACCEPTED.md#what-does-not-follow) alone cannot establish its commit. |

## When recovery is safe

A restored client cannot rewind the service. A restored **authority** can
lose a reservation that never produced a signature. In the [two physical
restores](RECOVERY.md#loss-of-the-authority), a backup at version 4 fell
behind mark 7. A second backup matched mark 0 yet lacked a committed
reservation. The supervisor withheld `latest`. Both roots reopened retired.

Before resuming, the [supervisor](POSTGRES.md#start-stop-and-recovery)
must exclude every old signer and primary, confirm the deployment and
root identity, and establish the latest complete state, including reader
checkpoints. A worker past its final ownership check still holds the seed.
Rolling back every copy together defeats local detection. If the allocation
boundary cannot be established, retire the root outside the restored
domain and provision a fresh seed. A public head omits unpublished reservations.

## What a deployment would still have to establish

- **Custody and randomness.** The [local CLI](REFERENCE.md#line-protocol)
  takes a 64-byte seed. The [service](lean/postgres/CylorService.lean)
  reads its seed and tokens from `/dev/urandom` and checks lengths. Trust
  the host entropy source, privileged accounts, private seed file, memory,
  backups and token delivery. Seed compromise exposes past and future keys.
  [Account isolation](POSTGRES.md#separate-accounts) supplies no evidence
  of secure erasure, side-channel resistance or physical fault resistance.
- **Operation.** The compiler, runtime, C bindings and IO drivers remain
  trusted. Drivers must perform the requested effects once, in order,
  with atomic writes and truthful acknowledgements. A selected installation
  needs evidence for [power-loss durability](https://www.postgresql.org/docs/17/wal-reliability.html),
  fencing and restore procedures. The service serializes requests and
  stops on uncertainty. Capacity is finite and the archive grows. No
  availability, delivery or global agreement guarantee follows.
- **Cryptography.** [Distinct HKDF inputs](SETUP.md#proofs-and-working-set)
  leave joint pseudorandomness under exposure open. The [combined argument](ACCEPTED.md#no-concrete-quantum-bound)
  attributes a disagreement below an accepted record to a policy violation,
  XMSS forgery or step collision. The publisher model rules out the first.
  The [reduction](REDUCTION.md) charges one-key XMSS security per block
  and seed replacement across roots. The [ideal-model calculation](XMSS-BOUND.md#two-workloads)
  bounds both terms with a single random function replacing SHA-512.
  Bounds for the specified hashes, including SHA3-512 binding, remain open.
  The [bounds assessment](BOUNDS.md) finds no numerical security level for
  classical or quantum adversaries. These parameters also lack
  [NIST approval](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-208.pdf#page=25).

## Repeat the review

On `3058a6f`,
Lean 4.15.0 checked 617 required theorems. With OpenSSL 3.5.5, the
reference matched 1,110 NIST cases, both published vectors and 29,727
Python verification cases. The C verifier accepted all 41 XMSS fixtures
and rejected each mutation. On PostgreSQL 17.12 in rootless Podman, the
service passed the contract and account checks. Six recovery cases
recorded 15 XMSS calls without repeating a leaf within any root.

Start in a clean checkout with the [Lean dependencies](REFERENCE.md#build-and-run).
The second line also downloads pinned NIST vectors and builds third-party
XMSS code. The last two lines need [PostgreSQL 17](POSTGRES.md) with
`pg_basebackup` and [rootless Podman](POSTGRES.md#separate-accounts), respectively.

```sh
make -C security check
make -C security crypto-nist xmss-reference
make -C security postgres postgres-recovery
make -C security postgres-accounts
```
