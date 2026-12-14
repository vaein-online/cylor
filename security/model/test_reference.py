"""A disposable end-to-end run of cylorRef. Only checkStore can pause a write."""
from functools import cache, partial
import json
import multiprocessing
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

import cylor
from history import History, Record
from test_crypto import SECURITY
from test_store import APP, DOC, EXE, StoreProcess, line


class Reference(StoreProcess):
    exe = EXE.with_name("cylorRef")

    def expect(self, expected, *words):
        """Stop at the first difference without dumping an entire signature."""
        print(line(*words), file=self.process.stdin, flush=True)
        actual = self.reply()
        if words[0] in ("plain", "publish"):
            self.check_private((self.path / "current").read_bytes())
        if actual != expected:
            pos = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b),
                       min(len(actual), len(expected)))
            path = SECURITY / ".build/reference-difference.json"
            path.parent.mkdir(exist_ok=True)
            path.write_text(json.dumps({"command": line(*words), "offset": pos,
                                        "lean": actual, "python": expected}, indent=2) + "\n")
            self.fail(f"{words[0]} reply, character {pos}: Lean {actual[pos:pos+40]!r}, "
                      f"Python {expected[pos:pos+40]!r}. See {path}")

    def test_bad_key(self):
        # A well-formed hex token with invalid key bytes is a verification
        # input. The three public checks must still answer.
        self.spawn("offline", "00")
        self.expect("invalid", "verify", "-", "-", "-")
        self.expect("invalid", "inspect", "-", "-", "-")
        self.expect("inconclusive", "compare", "-", "-", "-", "-", "-", "-")
        self.close()

        for command in ["inspect 00 zz 00", "compare 00 00 00 00 zz -",
                        "compare 00 00 00 00 00 zz"]:
            result = subprocess.run([self.exe, "offline", "00"], input=command + "\n",
                                    text=True, capture_output=True, timeout=10)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("expected hex", result.stderr)
            self.assertFalse(result.stdout)

    def check_large_app(self, key, app, row):
        # Hex encoding this application exceeds Linux's per-argument limit.
        # Both startup modes must consume exactly one application line.
        h = History(key, app)
        head = h.inspect(row).after
        for mode in ["create", "open"]:
            self.spawn(mode, "reader", self.path.with_name("large"), key, "@stdin", "compact")
            print(app.hex(), file=self.process.stdin, flush=True)
            self.assertEqual(self.reply(), "reader")
            if mode == "create":
                self.expect("linked", "receive", row.document, row.package, "-", "f")
            self.expect(line("state", 1, head.commitment, head.ordinal + 1, 1, 1, "-", "-", 1),
                        "state")
            self.close()

    def test_demo(self):
        fixture = json.loads(Path(__file__).with_name("reference.json").read_text())
        self.seed = bytes.fromhex(fixture["seed"])
        context = bytes.fromhex(fixture["context"])
        documents = [bytes.fromhex(m) for m in fixture["documents"]]
        with patch.object(cylor, "Xmss", cache(cylor.Xmss)):
            # Generate in parallel, let checkStore use the serial builder
            # for the burn, then rebuild in parallel on restart. The Python
            # oracle compares every key and record byte across these opens.
            parallel = partial(self.spawn, "--parallel")
            with patch.object(self, "spawn", parallel):
                p = self.publisher(0, create=True)
            key = p.pk
            # The demo spends positions 0 through 5. None may disclose z[32]
            # or any later checkpoint. Compute them with the Python model.
            self.unreleased = p._signer.slot(()).z[32::32]
            self.assertEqual(len(self.unreleased), 16)
            self.check_private((self.path / "current").read_bytes())
            self.close()
            print(f"0x00  public key {len(key)} bytes, next address 0")

            # EOF halfway through an even-length hex field must not spend
            # a position or commit a truncated document. Reopen to check both.
            for fragment in ["plain 00 aa", line("publish", APP, 0, "aa")]:
                result = subprocess.run([self.exe, "open", "publisher", self.path, key.hex()],
                                        input=self.seed.hex() + "\n" + fragment,
                                        text=True, capture_output=True, timeout=120)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("unterminated line", result.stderr)
                self.assertEqual(result.stdout.splitlines(), [line("key", key)])

            # Kill only the instrumented process. Both stores committed a
            # reservation, neither returned a signature. Drop both owners.
            with patch.object(self, "exe", EXE):
                self.assertEqual(self.start("open", "publisher", key), line("key", key))
                self.check_book(p, 0)
                p.stop = "reserved"
                with self.assertRaises(InterruptedError):
                    p.plain(context, DOC)
                self.kill_at("reserved", "plain", context, DOC)
            p.db.close()
            with patch.object(self, "spawn", parallel):
                p = self.publisher(0)
            self.expect("state 1 0", "state")
            sig = p.plain(context, DOC)
            self.expect(line("signature", sig), "plain", context, DOC)
            print(f"restart  address 0 burned, signature {len(sig)} bytes at 1")

            h = History(key, APP)
            rows = []
            for k, doc in enumerate(documents):
                row = p.publish(APP, k, doc)
                self.expect(line("package", row.package), "publish", APP, k, doc)
                rows.append(row)
            self.check_book(p, 4)
            large_app = bytes(65536)
            large_row = p.publish(large_app, 0, DOC)
            self.expect(line("package", large_row.package), "publish", large_app, 0, DOC)
            self.check_book(p, 5)
            self.close()
            p.db.close()

            p = self.publisher(0)
            retry = p.publish(APP, 2, documents[2])
            self.assertEqual(retry, rows[2])
            self.expect(line("package", retry.package), "publish", APP, 2, documents[2])
            self.expect("conflict", "publish", APP, 2, DOC)
            self.expect("state 6 0", "state")
            self.check_book(p, 0)
            self.close()
            p.db.close()
            print("published  0..2 at 2..4, retry after restart identical, 0 signing calls")

        # No test controls, address selector or implicit empty context.
        for command, error in [("pause reserved", "unknown publisher command"),
                               ("skip 1", "unknown publisher command"),
                               ("plain 7 00 ff", "unknown publisher command"),
                               ("plain  ff", "missing field")]:
            result = subprocess.run([self.exe, "open", "publisher", self.path, key.hex()],
                                    input=self.seed.hex() + "\n" + command + "\n",
                                    text=True, capture_output=True, timeout=10)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(error, result.stderr)

        self.spawn("offline", key)
        self.assertEqual(cylor.verify(key, context, DOC, sig), (1,))
        self.expect("valid 1", "verify", context, DOC, sig)
        damaged = sig[:-1] + bytes([sig[-1] ^ 1])
        self.assertIsNone(cylor.verify(key, context, DOC, damaged))
        self.expect("invalid", "verify", context, DOC, damaged)
        for row in rows:
            entry = h.inspect(row)
            self.expect(line("verified", entry.k, entry.before, entry.after.commitment,
                             entry.after.ordinal), "inspect", APP, row.document, row.package)
        a, middle, b = rows
        bad = Record(b.document, b.package[:-1])
        with self.assertRaises(ValueError):
            h.inspect(bad)
        self.expect("invalid", "inspect", APP, bad.document, bad.package)
        proof = h.inspect(middle).skip
        for left, right, bridge, expected in [
                (a, b, None, "inconclusive"), (b, a, proof, "agree"),
                (a, bad, proof, "inconclusive")]:
            self.assertEqual(h.compare(left, right, bridge), expected)
            self.expect(expected, "compare", APP, left.document, left.package,
                        right.document, right.package, bridge or "-")
        self.close()
        print("offline  valid 1, damaged signature invalid, truncated package invalid")
        print("compare  0 and 2 inconclusive, agree with the skip entry for 1")

        self.check_large_app(key, large_app, large_row)
        heads = []
        for name in ("full", "gap"):
            self.path = self.path.with_name(name)
            self.db = self.db.with_name(name + ".sqlite")
            r = self.reader(h, archive=False, create=True)
            for k, use_bridge, flags, verdict in fixture[name]:
                self.assertEqual(self.receive(r, rows[k], proof if use_bridge else None, flags),
                                 verdict)
            self.close()
            r.db.close()
            r = self.reader(h, archive=False)
            cp = r.checkpoint()
            self.assertEqual(cp.complete, name == "full")
            self.assertEqual(cp.verified_prefix, 3 if cp.complete else 1)
            heads.append(cp.head)
            print(f"{name} reader  count {cp.head.count}, prefix {cp.verified_prefix}, "
                  f"complete {cp.complete}, skipped {cp.skipped}")
            self.close()
            r.db.close()
        self.assertEqual(heads[0], heads[1])
        self.assertEqual(heads[0], h.inspect(b).after)
        print(f"same head after restart  {heads[0].commitment.hex()}")
        self.assertEqual(heads[0].commitment.hex(), fixture["head"])


if __name__ == "__main__":
    if "fork" in multiprocessing.get_all_start_methods():
        multiprocessing.set_start_method("fork")
    unittest.main()
