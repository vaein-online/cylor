"""Opt-in process checks for the four-way service on Linux, including recovery."""
import os
from pathlib import Path
import select
import signal
import socket
import subprocess
import time

import cylor
from history import HEADER, History, Record
import test_postgres_recovery as recovery
from test_postgres import APP, BIN, FACTS, PostgresCase, line, reply
from test_postgres_recovery import publish, signing


def thread_cpu(pid):
    """CPU nanoseconds per thread. A dedicated tree task can finish during a read."""
    used = {}
    for task in Path(f"/proc/{pid}/task").iterdir():
        try:
            used[task] = int((task / "schedstat").read_text().split()[0])
        except (FileNotFoundError, ProcessLookupError):
            pass
    return used


class ServiceTrees(PostgresCase):
    """Observe the ordinary executable without giving it any test hooks."""

    def observe(self, stream):
        """Count threads doing work while waiting for startup or a cache miss."""
        pid = self.process.pid
        start = thread_cpu(pid)
        peak = 0
        until = time.monotonic() + 120
        while not select.select([stream], [], [], .02)[0]:
            if time.monotonic() >= until:
                self.fail("service did not finish building")
            active = sum(ns - start.get(t, 0) >= 1_000_000 for t, ns in thread_cpu(pid).items())
            peak = max(peak, active)
        self.assertEqual(peak, 4 if self.parallel else 1)

    def greeting(self):
        self.observe(self.process.stdout)
        return super().greeting()

    def building_request(self, *request):
        with socket.socket(socket.AF_UNIX) as client:
            client.settimeout(120)
            client.connect(str(self.run_dir / "clients"))
            client.sendall((line(*self.who, *request) + "\n").encode())
            self.observe(client)
            return reply(client)

    def certificate(self):
        raw = self.root_sql("encode(certificate,'hex')", "branch", " AND level=1")
        cert = bytes.fromhex(raw)
        self.assertTrue(cert)
        return cert

    def mixed(self, create_parallel):
        self.parallel = create_parallel
        flags = ("--parallel", "--archive-bytes", 0) if self.parallel else ()
        key_line, root, first = self.spawn("cylorService", "create", 0x10, 1, *flags)
        key = bytes.fromhex(key_line.removeprefix("key "))
        history = History(key, APP)
        self.root = history.root.hex()
        self.assertEqual(root, "root " + self.root)
        self.who = self.owner(first)
        for command in ["trace", "pause reserved", "hold returned 1", "fail mark"]:
            self.assertEqual(self.control(*command.split()), "error unknown command")

        def record(k):
            answer = self.building_request(*publish(k))
            self.assertTrue(answer.startswith("package "))
            item = Record(publish(k)[-1], bytes.fromhex(answer[8:]))
            entry = history.inspect(item)
            self.assertEqual((entry.k, entry.after.ordinal), (k, k))
            self.assertTrue(item.package[HEADER + 1:].startswith(self.certificate()))
            return item

        zero = record(0)
        cert = self.certificate()
        self.assertEqual(self.branch(), "1")

        def check_budget(number):
            reader = self.control("reader", number, APP, "archive")
            self.assertTrue(reader.startswith("reader "))
            verdict = self.client(self.who, "receive", number, reader.split()[1], APP, "archive",
                                  zero.document, zero.package, "-", "f")
            self.assertEqual(verdict, "archive-limit" if self.parallel else "linked")

        check_budget(1)
        self.kill()
        self.parallel = not create_parallel
        flags = ("--archive-bytes", 0, "--parallel") if self.parallel else ()
        opened = self.spawn("cylorService", "serve", *flags)
        self.assertEqual(opened[:2], [key_line, root])
        self.assertTrue(opened[2].startswith("stopped"))
        old = self.who
        self.who = self.owner(self.control("recover", *FACTS))
        self.assertEqual(self.who[:2], (1, 1))
        self.assertEqual(self.client(old, *publish(1)), "refused")
        record(1)
        self.assertEqual(self.branch(), "1")
        self.assertTrue(self.certificate() == cert, "certificate changed across restart")
        check_budget(2)

        if self.parallel:
            # Reach the next slot through real reservations in the smallest two-level profile.
            for i in range(2, history.width + 1):
                doc = cylor.U32(i)
                request = ("plain", APP, doc)
                if i == history.width:
                    answer = self.building_request(*request)
                    self.assertEqual(self.branch(), "2")
                    replacement = self.certificate()
                    self.assertTrue(replacement != cert)
                    cert = replacement
                else:
                    answer = self.client(self.who, *request)
                self.assertTrue(answer.startswith("signature "))
                sig = bytes.fromhex(answer[10:])
                self.assertEqual(cylor.verify(key, APP, doc, sig), divmod(i, history.width))
                self.assertTrue(sig[1:].startswith(cert))

    def test_serial_to_parallel(self):
        self.mixed(False)

    def test_parallel_to_serial(self):
        self.mixed(True)

    def test_invalid_options(self):
        command = ["create", self.dir, self.run_dir, self.signer, "16", "1"]
        for args in [["--bench", "parallel", *command], [*command, "--parallel", "--parallel"],
                     ["--parallel", *command, "--parallel"], [*command, "--parallel", "--archive-bytes"],
                     [*command, "--archive-bytes", "0", "--archive-bytes", "1"]]:
            result = subprocess.run([BIN / "cylorService", *args], input=b"", capture_output=True, timeout=10)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(b"cylorService create", result.stderr)
            self.assertFalse(self.dir.exists())


class ParallelRecovery(recovery.Recovery):
    """Repeat the recovery scenarios, plus a live four-worker interruption."""

    service_flags = ("--parallel",)

    def stop_build(self):
        """Freeze the whole process while four threads are actually doing work."""
        self.waiting = self.queue(publish(0))
        start = thread_cpu(self.process.pid)
        until = time.monotonic() + 60
        while time.monotonic() < until:
            time.sleep(.01)
            active = [t for t, ns in thread_cpu(self.process.pid).items() if ns - start.get(t, 0) >= 1_000_000]
            if len(active) >= 4:
                self.process.send_signal(signal.SIGSTOP)
                pid, status = os.waitpid(self.process.pid, os.WUNTRACED)
                self.assertEqual(pid, self.process.pid)
                self.assertTrue(os.WIFSTOPPED(status))
                self.assertTrue(all(t.exists() for t in active))
                print("  four threads consumed CPU during child build, process stopped")
                self.branch_is(0)
                self.assertEqual(self.version(), self.mark())
                self.archive()
                return
        self.fail("did not observe four active build threads")

    def stale(self, building=False):
        generation, version = self.version()
        self.replace_owner()
        if building:
            self.process.send_signal(signal.SIGCONT)
            answer = reply(self.waiting)
        else:
            answer = self.resume()
        self.check_reply(answer, "halted")
        self.trace()
        self.assertEqual(self.version(), (generation + 1, version + 1))
        self.assertEqual(self.mark(), (generation, version))
        self.archive()
        print(f"  replaced generation {generation} -> halted, no stale commit, head={len(self.records)}")
        self.recover()

    def test_in_flight(self):
        self.create(0x11)
        self.stop_build()
        self.interrupt()
        self.assertEqual(self.restart(), "stopped")
        self.recover()
        self.branch_is(0)

        # Let another build finish under a replaced owner. No reservation,
        # activation, signature or publication can result from it.
        self.stop_build()
        self.stale(building=True)
        self.branch_is(0)

        # Crash after a durable parent burn, then replace the owner after
        # the next parent XMSS returns but before activation commits.
        self.hold(publish(0), "reserved", "commit reserved")
        self.interrupt()
        self.assertEqual(self.restart(), "stopped")
        self.recover()
        self.branch_is(1)
        self.hold(publish(0), "returned", signing(1))
        self.stale()
        self.branch_is(2)

        self.hold(publish(0), "activated", signing(2) + " commit activated")
        self.branch_is(3, 0)
        cert = bytes.fromhex(self.root_sql("encode(certificate,'hex')", "branch", " AND level=1"))
        self.trees[cert[136:200].hex()] = "2/"
        delivered = self.resume()
        self.trace(signing("2/0") + " commit deliver")
        self.committed(0, 2 * self.history.width, delivered)

        # A stale owner with a completed leaf signature cannot publish it.
        self.hold(publish(1), "returned", signing("2/1"))
        self.stale()
        self.branch_is(3, 2)
        delivered = self.client(self.who, *publish(1))
        self.trace(signing("2/2") + " commit deliver")
        self.committed(1, 2 * self.history.width + 2, delivered)
        self.branch_is(3, 3)
        for k, record in enumerate(self.records):
            self.assertTrue(record.package[HEADER + 1:].startswith(cert))
            self.retry(k)
