"""Exercise native task errors, disposable caches and the existing commit boundaries."""
import hashlib
import hmac
import os
import signal
import subprocess
import tempfile
import time
import unittest
from pathlib import Path

import bench_reference as b
from bench_pauses import Publisher, cache_bytes
import cylor


class Pauses(unittest.TestCase):
    def setUp(self):
        stores = tempfile.TemporaryDirectory()
        self.addCleanup(stores.cleanup)
        cpus = os.sched_getaffinity(0)
        b.CPU, b.STORE = min(cpus), Path(stores.name)
        seed = hashlib.sha512(self.id().encode()).digest()
        self.root = Publisher(0x10, "parallel+ahead+disk", cpus, seed, test=True)
        self.addCleanup(self.root.discard)

    def kill(self):
        session, self.root.session = self.root.session, None
        session.proc.kill()
        self.assertEqual(session.close()["exit"], -signal.SIGKILL)

    def kill_at(self, event, *command):
        ask = self.root.session.ask
        self.assertEqual(ask("pause", event)[0], "armed")
        self.assertEqual(ask(*command)[0], "paused " + event)
        self.kill()

    def reopen(self, address):
        self.root.start()
        state = self.root.state()
        self.assertEqual((state["next"], state["signing_calls"]), (address, 0))

    def sign(self, *address):
        doc = bytes(str(address), "ascii")
        sig, _ = self.root.plain(doc)
        self.assertEqual(cylor.verify(self.root.key, b.CONTEXT, doc, sig), address)
        cert = b.frontier(self.root)[2][0]
        self.assertTrue(sig[1:].startswith(cert))
        return cert

    def test_tasks(self):
        subprocess.run([b.BIN / "benchPauses", "test-tasks"], check=True, timeout=30)

    def test_during_build(self):
        # Interrupt the actual reference in a live tree job, before any
        # reservation. Reopen on one core with exactly the same public key.
        r = self.root
        r.test, r.mode = False, "parallel"
        r.start(True)
        before = (r.path / "current").read_bytes()
        self.assertEqual(r.session.memory()["threads"], 1)
        r.session.send("plain", b.CONTEXT, b"burn?")
        deadline = time.monotonic() + 30
        while r.session.memory()["threads"] < 2:
            self.assertLess(time.monotonic(), deadline)
            time.sleep(0.001)
        self.kill()
        self.assertEqual((r.path / "current").read_bytes(), before)
        r.mode = "serial"
        self.reopen("0")
        serial, _ = r.plain(b"same document")
        self.assertIsInstance(serial, bytes)
        self.assertEqual(cylor.verify(r.key, b.CONTEXT, b"same document", serial), (0, 0))
        r.close()
        # A separate disposable replay checks the actual two CLI modes
        # byte for byte, including the parent record and its reuse.
        with Publisher(r.profile, "parallel", r.cpus, r.seed) as replay:
            replay.start(True)
            self.assertEqual(replay.key, r.key)
            self.assertEqual(replay.plain(b"same document")[0], serial)
            self.assertEqual(replay.state()["signing_calls"], 2)
            replay.close()
            replay.start()
            r.start()
            self.assertEqual(replay.plain(b"after restart")[0], r.plain(b"after restart")[0])
            self.assertEqual(replay.state(), r.state())
            self.assertEqual(r.state()["signing_calls"], 1)
            replay.close()
            r.close()

    def test_cache_and_recovery(self):
        r = self.root
        r.start(True)
        plain = ("plain", b.CONTEXT, b"x")
        # EOF at the pause must not be caught as a cache write failure.
        before = (r.path / "current").read_bytes()
        self.assertEqual(r.session.ask("pause", "cache-staged")[0], "armed")
        self.assertEqual(r.session.ask(*plain)[0], "paused cache-staged")
        session, r.session = r.session, None
        session.proc.stdin.close()
        session.proc.stdin = None
        output = session.proc.stdout.read()
        self.assertNotEqual(session.close()["exit"], 0)
        self.assertEqual(output, "")
        self.assertEqual((r.path / "current").read_bytes(), before)
        self.reopen("0")
        self.kill_at("cache-staged", *plain)
        self.assertTrue((r.cache / "writing").is_file())
        # Only the root was installed. The staged child is unusable.
        self.assertEqual(cache_bytes(r.cache), 2048 * 64)
        self.reopen("0")
        self.kill_at("parent-reserved", *plain)
        self.reopen("1")
        cert = self.sign(1, 0)
        file = r.cache / "nodes-1-0"
        good = file.read_bytes()
        # The whole file is a public tag and the pre-order Merkle nodes.
        # Recompute each join independently up to the certified root.
        self.assertEqual(len(good), 2048 * 64)
        prk = hmac.digest(cylor.MARK, r.seed, "sha512")

        def derive(label):
            info = cylor.F(label, r.key[:5], cylor.path([1]), cylor.U32(0))
            return hmac.digest(prk, info + b"\x01", "sha512")

        self.assertEqual(good[:64], hmac.digest(derive(b"bench-nodes-v1"), good[64:], "sha512"))
        pub = cylor.Pub(derive(b"xmss-pub"))
        values = iter(good[i:i + 64] for i in range(64, len(good), 64))

        def visit(n, i):
            node = next(values)
            if n:
                self.assertEqual(node, pub.rand_hash(visit(n - 1, i * 2), visit(n - 1, i * 2 + 1),
                                                     2, 0, n - 1, i))
            return node

        self.assertEqual(visit(10, 0), cert[136:200])
        self.assertIsNone(next(values, None))
        before = (r.path / "current").read_bytes()
        self.kill_at("ahead-built", "prepare")
        self.assertEqual((r.path / "current").read_bytes(), before)
        stale = file.read_bytes()  # valid, same seed and level, but for the next slot
        self.assertNotEqual(stale, good)
        damaged = good[:-1] + bytes([good[-1] ^ 1])  # leaf only, stored root intact
        for i, bad in enumerate([stale, good[:-1], damaged], 1):
            file.write_bytes(bad)
            self.reopen(f"1/{i}")
            self.assertEqual(self.sign(1, i), cert)
            self.assertEqual(r.state()["signing_calls"], 1)
            r.close()
            self.assertEqual(file.read_bytes(), good)
        self.reopen("1/4")
        self.kill_at("cache-hit", *plain)
        self.reopen("1/4")
        self.kill_at("reserved", *plain)
        self.reopen("1/5")
        r.close()
        b.jump(r, 1, 511)
        self.reopen("1/511")
        self.assertEqual(r.session.ask("prepare")[0], "prepared 2/0 2")
        self.assertEqual(self.sign(1, 511), cert)
        self.kill_at("activated", *plain)
        self.reopen("2/0")
        activated = b.frontier(r)[2][0]
        self.assertNotEqual(activated, cert)
        self.assertEqual(self.sign(2, 0), activated)
        self.assertEqual(r.state()["signing_calls"], 1)
        r.close()


if __name__ == "__main__":
    unittest.main(verbosity=2)
