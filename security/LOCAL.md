# Recovery in a new Lean process

**Research only. Restoring a snapshot can reuse signing positions or roll
back reader checkpoints.** A seed and a public key cannot tell you which
reservations have already been spent. Use disposable test seeds, one
publisher directory per root and one directory per reader.

Run `make -C security recovery` on Linux with the
[native build dependencies](README.md#native-digests-and-v3-derivations).
The [test](model/test_store.py) launches [checkStore](lean/crypto/CheckStore.lean),
waits for a named write boundary, sends the process `SIGKILL`, waits for
its death and opens the same directory in a fresh process. It compares
the results with the [Python SQLite stores](model/history_store.py).
`make -C security crypto` includes the short reader restart and scope test.

## What survives each kill

This is one run with profile `0x10`, two levels of 512 positions. Each
attempt asks for record 0 of the same application. The next address
names the next reservation, which can be a parent.

| Last event before the kill | Next address after restart | Next application index | What can be recovered |
|---|---|---:|---|
| Child 0 signed, activation staged | (1) | 0 | No child. The parent reservation spends the entire subtree. |
| Child 1 activation committed | (1, 0) | 0 | The exact certificate of child 1. |
| Bottom position (1, 0) reserved | (1, 1) | 0 | The certificate, no row. |
| Package at (1, 1) staged | (1, 2) | 0 | The certificate, no row. |
| Row at (1, 2) committed, reply lost | (1, 3) | 1 | The commitment, package and skip entry. Retry returns the same bytes with zero signing calls. |

A second application and plain v3 signatures continue on the same
allocator. The test compares the active certificates, application heads,
packages, skips and signatures byte for byte. Another run signs 511
plain documents under profile `0x00` and publishes at position 511.
After restart new work is exhausted. Record 0 still answers a retry.

Reader writes are interrupted before and after checkpoint and evidence
commits. In the [public history](../docs/cylor-xmss-history.md#what-a-reader-learns)
both readers reach count 7. The compact reader checked record 0 and
skipped [1, 3) and [4, 5). The archive reader adopted record 1 and
skipped [2, 3) and [4, 5). Their verified prefixes remain 1 and 0.
Both retain the two records of each conflict, including the exact
bridge when it explains an order violation. Both implementations replay
those tuples. After compaction an unretained old record gives `old`
where the archive can still answer `stale`.

The short test also demonstrates rollback. After a process kill, the
reader recovers its first accepted record. Replacing the image with its
earlier copy from genesis makes the next process report count 0 again.
Both images have valid checksums and the same scope.

## Try a restart

The example creates fresh directories, publishes the document `ff`
under application `00`, retrieves the committed row in a second process
and restarts a reader. Keep the printed key and the original document
separately. The publisher takes a 64-byte test seed on the first line
of standard input. It never saves that seed or the document.

```sh
cd security/lean/crypto
lake build checkStore
store=.lake/build/bin/checkStore
dir=$(mktemp -d)
seed=$(head -c 64 /dev/urandom | xxd -p -c 64)
printf '%s\n' "$seed" 'publish 00 0 ff' | "$store" create publisher "$dir/p" 0 > "$dir/out"
key=$(awk '/^key / {print $2}' "$dir/out")
printf '%s\n' "$seed" 'recover 00 0' 'state' | "$store" open publisher "$dir/p" "$key" > "$dir/retry"
package=$(awk '/^row / {print $2}' "$dir/retry")
test "$package" = "$(awk '/^package / {print $2}' "$dir/out")"
printf 'receive ff %s - f\n' "$package" | "$store" create reader "$dir/r" "$key" 00 compact
echo state | "$store" open reader "$dir/r" "$key" 00 compact
```

Use decimal profile numbers and indices, lowercase hex for bytes, `-`
for empty bytes or an absent bridge, and `.` for a present empty bridge.
A publisher answers `publish APP K DOC`, `recover APP K`, `head APP`,
`plain CONTEXT DOC` and `state`. Its state line gives the next reservation,
signing calls since open and active certificates. A reader takes
`receive DOC PACKAGE BRIDGE FLAGS` with `a` for adoption, `f` for full
coverage, `af` for both or `-` for neither. Its `state` shows count,
commitment, next ordinal, verified prefix, completeness, adopted index,
gaps and number retained. `retained` gives the records newest first and
`evidence` rechecks and prints each conflict in insertion order.

## What the store must guarantee

- [Lean](lean/crypto/CylorLocal.lean) implements the [signer](SIGNER.md)
  and [history](HISTORY.md) storage interfaces. Creation requires a new
  directory. Restart requires an existing `current` file of the expected
  role, revision and full public key. A reader also pins the application
  and compact or archive policy. It verifies the retained records again.
  The signer checks the seed's instance identifier and profile on open.
  A failed seed check can consume an owner generation.
- The [Linux helper](lean/crypto/local_store.c) holds a nonblocking
  exclusive `flock` on the directory through all signing calls and replies.
  A competing opener fails. Reads and writes use that directory handle.
  A symlink or shared hard link to another store's image is refused.
  Each process runs one synchronous session.
  Use callbacks only within their lock lifetime. The tests assume a
  trusted, stable path, cooperating processes and no other writers.
- Each write stages a complete image in `pending`, syncs the file, renames
  it to `current` and syncs the directory before acknowledging. An open
  syncs the directory and its parent. It never recovers from `pending`.
  An I/O error stops the process. Reopen to find out which image landed.
  This assumes a local filesystem with atomic same-directory rename,
  working locks and durable `fsync`. Rewriting every row and retained
  record suits small tests.
- The checksum detects accidental damage. It gives no authenticity or
  freshness. A copied directory, a second store for the same seed or a
  restored snapshot can defeat exclusion or undo reservations, coverage
  and evidence. The process tests cover neither power cuts nor a hostile
  store. The storage assumptions in the [protected backend contract](BACKEND.md)
  remain open. No Lean theorem establishes filesystem behavior.
