# Run the Cylor reference

[`cylorRef`](lean/crypto/Reference.lean) is the native Lean executable for
[v3](../docs/cylor-xmss-spec.md) and [history revision 2](../docs/cylor-xmss-history.md).
**Research only. Use a fresh, disposable seed and a new directory for
each experiment.** A copy of a seed and an old store can sign twice at
the same position. A restored reader can forget records it checked.

## Build and run

Use x86-64 Linux, Make, a C11 compiler, `pkg-config`, OpenSSL 3 development
files, Python 3.10+ with SQLite and [elan](https://github.com/leanprover/elan)
on `PATH`. On Ubuntu the system packages are `build-essential`,
`pkg-config`, `libssl-dev` and `python3`. Install the [pinned Lean
toolchain](lean/lean-toolchain) once. Run from the checkout root.

```sh
elan toolchain install "$(cat security/lean/lean-toolchain)"
make -C security demo
```

This builds both the reference and a separate process that can pause at
a storage boundary. The [driver](model/test_reference.py) runs Lean and
the [Python model](model/history_store.py) in temporary directories with
the same [public fixture](model/reference.json). It removes the stores
on exit. With the toolchain installed the checks run offline.

```text
0x00  public key 265 bytes, next address 0
restart  address 0 burned, signature 9161 bytes at 1
published  0..2 at 2..4, retry after restart identical, 0 signing calls
offline  valid 1, damaged signature invalid, truncated package invalid
compare  0 and 2 inconclusive, agree with the skip entry for 1
full reader  count 3, prefix 3, complete True, skipped ()
gap reader  count 3, prefix 1, complete False, skipped ((1, 2),)
same head after restart  2c68e5666b704c50bc21f20534263f0ca62f0241cc459aedb96a6501527598fe8abadd6aaf096051438e1f64a44b6d8a71c938e337683b5a99800bc5b9665102
```

The driver kills [checkStore](lean/crypto/CheckStore.lean) after the
reservation for address 0 reaches disk. The next `cylorRef` process uses
address 1. Both readers check records 0 and 2. Only the first reader
checks the signature of record 1. The second uses the skip entry for 1
to recompute the commitment leading to 2. Its request for a full audit
returns `incomplete` without moving the checkpoint. Allowing the bridge
moves the head and records the half-open gap [1, 2). Reopening both
readers preserves that difference.

## Use the executable directly

Build just the reference with the first command. The Bash example
creates a new key, signs one document and publishes two consecutive
records under application `00`. It checks the retry in a new process,
then uses only public inputs for verification, comparison and reading.

```bash
(cd security/lean/crypto && lake build cylorRef)
(
  set -euo pipefail
  bin=security/lean/crypto/.lake/build/bin/cylorRef
  dir=$(mktemp -d)
  trap 'rm -rf "$dir"' EXIT
  seed=$(python3 -c 'import secrets; print(secrets.token_hex(64))')
  printf '%s\n' "$seed" 'plain 01 ff' 'publish 00 0 aa' 'publish 00 1 bb' |
    "$bin" create publisher "$dir/p" 0 > "$dir/out"
  key=$(awk '/^key / {print $2}' "$dir/out")
  sig=$(awk '/^signature / {print $2}' "$dir/out")
  first=$(awk '/^package / && ++n == 1 {print $2}' "$dir/out")
  last=$(awk '/^package / && ++n == 2 {print $2}' "$dir/out")

  printf '%s\n' "$seed" 'publish 00 1 bb' state |
    "$bin" open publisher "$dir/p" "$key" > "$dir/retry"
  test "$last" = "$(awk '/^package / {print $2}' "$dir/retry")"
  grep '^state 3 0$' "$dir/retry"

  printf '%s\n' "verify 01 ff $sig" "inspect 00 bb $last" \
    "compare 00 aa $first bb $last -" | "$bin" offline "$key"
  printf '%s\n' "receive aa $first - f" "receive bb $last - f" |
    "$bin" create reader "$dir/r" "$key" 00 compact
  echo state | "$bin" open reader "$dir/r" "$key" 00 compact
)
```

Expect `state 3 0`, `valid 0`, `verified 1 … 2`, `agree`, `reader`, two
`linked` replies, another `reader` and `state 2 … 3 2 1 - - 1`.
The last line says the reader checked both signatures and kept one
record. The application must pin the public key independently when it
comes from another party.

### Building trees in parallel

With four cores available, use `cylorRef --parallel create publisher DIR PROFILE`
and `cylorRef --parallel open publisher DIR KEY`. Each tree splits into four
subtrees. Both commands still wait for the whole build, including on error.
You can switch back to one core on any open by omitting the flag. There is
no extra file to keep or restore. See the [pause comparison](BENCHMARK.md#shortening-pauses)
for height 10 and the [matched runs at heights 16 and 20](BENCHMARK.md#one-or-four-cores-at-heights-16-and-20)
for elapsed time, processor time and peak memory on `0x07` and `0x0b`.

### Line protocol

Run `cylorRef --help` for the command list. Separate fields with one
space. Use decimal numbers, lowercase hex for bytes and `-` for empty
bytes. For a bridge, `-` means absent, `.` means present but empty and
hex encodes the intervening skip entries in increasing index order.
Send one command per line on stdin and read one reply per line on
stdout. Terminate every input line with a newline, including the last
one. EOF between lines closes the session. A partial line fails before
dispatch, even if the truncated document ends in valid hex. Malformed
hex is an input error even under an invalid key.
The warning goes to stderr. Check the
reply for a verdict even on exit status zero. A process error, including
a provider or file error, stops the session. Reopen the existing store
to determine what committed.

**Publisher.** `create publisher DIR PROFILE` generates the full root in a
new directory. Use the [sizing calculator](SIZING.md) or the
[profile recommendations](DEFAULTS.md) and pass the profile byte in decimal.
`open publisher DIR KEY` reopens it with the pinned public
key. Both expect the 64-byte seed in hex on the first line of stdin and
print `key KEY`. Keep the seed and original documents separately. Plain
requests and all applications use the same allocator.

| Command | Reply |
|---|---|
| `plain CONTEXT DOC` | `signature SIG` at the next available position. The two history namespaces are reserved. |
| `publish APP K DOC` | `package PACKAGE` after commit. Repeating the same request retrieves the exact package. A changed [document digest](PUBLISHER.md#what-lean-proves) conflicts. A new record must use the next index. |
| `recover APP K` | `row PACKAGE SKIP` or `none`. |
| `head APP` | `head COUNT COMMITMENT`, with `-` before the first publication. |
| `state` | `state NEXT CALLS [CERT …]`. The next reservation may be a parent or `exhausted`. Calls count XMSS signing attempts since open. |

The [publisher](HISTORY.md) also reports `refused`, `conflict` or
`exhausted`. Stop on `storage-error`, `lost-ownership`, `failed` or
`closed`. Only publication supports exact retries. Repeating a plain
signature consumes another position.

**Offline.** `offline KEY` takes no seed, checkpoint or store. It answers
the following commands immediately, without a greeting.

| Command | Reply |
|---|---|
| `verify CONTEXT DOC SIG` | [`V3.verify`](VERIFY.md) returns `valid ADDRESS` (digits separated by `/`) or `invalid`. |
| `inspect APP DOC PACKAGE` | [`History.inspect`](lean/Cylor/Comparison.lean) authenticates one endpoint. Replies are `verified K BEFORE AFTER ORDINAL`, `invalid` or `impossible`. The two commitments bracket this record. |
| `compare APP DOC PACKAGE DOC PACKAGE BRIDGE` | `agree`, `conflict` or `inconclusive` after checking signed records under the same key and application. Keep the input records and bridge for replay. |

**Reader.** `create reader DIR KEY APP compact|archive` starts at genesis.
`open reader DIR KEY APP compact|archive` requires the same scope and
rechecks retained records. For either mode, pass `@stdin` in place of
`APP` to supply the hex application on the first line of stdin. This
avoids the operating system's argument length limit. Both modes print
`reader` once the scope is ready.

- `receive DOC PACKAGE BRIDGE FLAGS` advances only on `linked`, `bridged`
  or `adopted`. Use `-` for ordinary reading, `f` to require full coverage,
  `a` to opt into adoption or `af` to request both. Adoption cannot
  establish full coverage. See the [reader rules](../docs/cylor-xmss-history.md#reader-rules).
- `state` reads the durable [checkpoint](READER.md) separately from
  verification. Its fields are `state COUNT COMMITMENT NEXT_ORDINAL PREFIX
  COMPLETE ADOPTED GAPS KEPT`. The first three values give the head.
  `PREFIX` counts consecutive signatures checked from genesis.
  `COMPLETE` is 1 exactly when the prefix equals the count. Adoption and
  skipped ranges use `-` when absent. Gaps are comma-separated `start:end`
  pairs with exclusive ends.
- `retained` lists document/package pairs newest first. `evidence` checks
  stored conflicts again and lists both pairs and the bridge for each.

## Conformance from a clean checkout

```sh
make -C security conformance
```

The [Makefile](Makefile) stops on a failed check. The first two targets
also run as separate [CI jobs](../.github/workflows/lean.yml) on pushes
to main and pull requests.

| Target | Evidence |
|---|---|
| `lean` | [Proof audit](README.md#check-the-lean-proofs) on clean and cached builds, eight rejection cases, backend simulation, 6,724 allocator traces, 256 layouts, 103 binary fixtures, 2,567 signer inputs, 1,612 publisher steps and 28 reader intervals. |
| `crypto` | Digest and derivation tests, real trees, 2,885 offline checks, transport and bridge cases, local restart and the demo above. |
| `signing` | [Four scenarios](model/test_signing.py) including the [v3 §9 vector](../docs/cylor-xmss-spec.md#9-reproducibility-checks). At `0x22` both implementations produce the published root identifier and identical 28,137-byte signature at `0/0/0`. The test checks its SHA-512 digest. |
| `packages` | [Five scenarios](model/test_packages.py) including the [public history](../docs/cylor-xmss-history.md#reproduce-the-results). Lean reproduces all seven packages, seven skips and eight commitments, checking the published genesis, package 0 digest and final commitment. |
| `recovery` | [19 process kills](LOCAL.md), exact retries after lost replies and exhaustion, retained coverage and conflict evidence against SQLite, and a rollback counterexample. |

To diagnose a difference, rerun `make -C security demo`. The fixture's
reader steps are `[record index, use bridge, flags, expected reply]`.
The driver checks the exact key, signature, packages, skip entries,
verdicts, publisher state and reader checkpoints. It also publishes
under a separate 65,536-byte application and checks the reader before
and after restart using `@stdin`. A differing command
reply saves that single request, both answers and the first differing
character offset in `security/.build/reference-difference.json`.
To retain the binary codec inputs and expected replies, run
`python3 -B security/model/test_records.py --published --dump security/.build/records`
after the proof build. See `cases.tsv` there. The broader
`make -C security check` also runs the full verification corpus, compact
transport, Python suites and bounds.

## Measurements

One run on an Intel Core Ultra 7 265K (20 cores), Ubuntu 26.04.1 x86-64,
Linux 7.0.0-48-generic, elan 4.2.3, Lean 4.15.0 (`11651562caae`),
Lake 5.0.0, GCC 15.2.0, GNU Make 4.4.1, pkg-config 2.5.1, OpenSSL
3.5.5, Python 3.14.4 and SQLite 3.46.1. Each time and peak resident
set size below covers a separate native process, including startup and
local storage, excluding the build, Python and the offline check.

| Profile | Levels × positions per slot | Key / signature bytes | Create root (s / KiB) | Reopen and sign once (s / KiB) | Verified address |
|---|---|---:|---:|---:|---|
| `0x00` | 1 × 512 | 265 / 9,161 | 5.53 / 16,248 | 5.62 / 17,560 | `0` |
| `0x01` | 1 × 1,024 | 265 / 9,161 | 5.56 / 16,436 | 5.67 / 17,380 | `0` |
| `0x10` | 2 × 512 | 265 / 18,517 | 5.53 / 16,424 | 10.96 / 18,792 | `0/0` |
| `0x20` | 3 × 512 | 265 / 27,873 | 5.55 / 16,304 | 16.49 / 19,832 | `0/0/0` |
| `0x22` | 3 × 2,048 | 397 / 28,137 | 11.21 / 16,124 | 33.02 / 20,716 | `0/0/0` |

[Root generation](SETUP.md) builds every XMSS tree in the root slot.
The first signature rebuilds that slot and creates the required child
slots and certificates. Even a 512-position slot builds all 1,024 leaves
of a height-10 tree. At 2,048 positions each slot needs two trees.
These are single observations of a cold start. The
[benchmark](BENCHMARK.md) has the measurements for choosing a profile:
steady signing, rollovers, verification, histories, and one whole tree of
height 16 and of height 20.

All 256 profile bytes have layout and arithmetic checks. The
[height-16 and height-20 cases](XMSS.md) exercise individual paths.
Only height-10 trees have full key generation measurements here.
Repeat with GNU time after building `cylorRef`.

```bash
set -euo pipefail
bin=security/lean/crypto/.lake/build/bin/cylorRef
for profile in 0 1 16 32 34; do
  (
    set -euo pipefail
    dir=$(mktemp -d)
    trap 'rm -rf "$dir"' EXIT
    python3 -c 'import secrets; print(secrets.token_hex(64))' > "$dir/seed"
    /usr/bin/time -f "$profile create %e s %M KiB" "$bin" create publisher \
      "$dir/p" "$profile" < "$dir/seed" > "$dir/key"
    key=$(awk '/^key / {print $2}' "$dir/key")
    { cat "$dir/seed"; echo 'plain 00 ff'; } |
      /usr/bin/time -f "$profile plain %e s %M KiB" "$bin" open publisher \
        "$dir/p" "$key" > "$dir/out"
    sig=$(awk '/^signature / {print $2}' "$dir/out")
    printf 'verify 00 ff %s\n' "$sig" | "$bin" offline "$key" | grep '^valid '
    echo "$profile key $(("${#key}" / 2)) sig $(("${#sig}" / 2))"
  )
done
```

## Assumptions and limits

- The [proofs](README.md#check-the-lean-proofs) cover the specified
  machines and verification rules. The native run trusts the Lean
  toolchain and runtime, the [two OpenSSL digests](README.md#what-the-executable-trusts)
  and the [Linux store](LOCAL.md#what-the-store-must-guarantee). The
  [publisher](HISTORY.md#publication) and [reader](HISTORY.md#reader-storage)
  programs have proofs of effect order. The reader needs confirmation
  of the exact saved image before it moves its checkpoint. Replay and
  fault tests exercise the IO drivers. A conformance run gives no
  cryptographic strength estimate or certification.
- The local store assumes a stable path, cooperating processes, exclusive
  locks, atomic rename and durable file and directory sync. Use one
  publisher directory per root. Shared or hostile storage, snapshot
  restores, cloned signers and production deployments are unsupported.
  The separate [PostgreSQL service](POSTGRES.md) keeps authoritative
  state outside client snapshots. Its [restore tests](RECOVERY.md)
  show why the [assurance review](ASSURANCE.md) still requires independent
  evidence of freshness and exclusive control.
- **Limit.** The reference exposes no address selector, fast-forward
  or fault injection. A normal signer must always reserve through the
  shared allocator. Only the test benches construct arbitrary positions
  or interrupt a write.
- **Limit.** A verified endpoint or an `agree` reply carries no audit
  claim. Only the reader has the record of which signatures it checked.
