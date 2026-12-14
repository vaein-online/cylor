"""Build a separate Cargo project, then exercise its online and offline halves."""
import os
import shutil
import socket
import subprocess

import cylor_v1 as api
from test_client import ClientCase, REF
from test_client_peer import forward
from test_crypto import SECURITY


def build(root, pinned):
    """Copy only the app and library inputs. No workspace, test peer or Git history."""
    app = root / "app"
    repo = root / "cylor"
    library = repo / "security/client/rust"
    for source, dest in (("rust-example", app), ("rust", library)):
        src = SECURITY / "client" / source
        shutil.copytree(src / "src", dest / "src")
        shutil.copy(src / "Cargo.toml", dest)
    shutil.copy(SECURITY / "client/rust/README.md", library)
    shutil.copy(SECURITY / "client/rust-example/Cargo.lock", app)

    manifest = app / "Cargo.toml"
    path = 'path = "../cylor/security/client/rust"'
    manifest.write_text(manifest.read_text().replace('path = "../rust"', path))
    host = next(line.split()[1] for line in subprocess.check_output(
        ["rustc", "-vV"], text=True).splitlines() if line.startswith("host:"))
    cargo = ["cargo", "build", "--target", host, "--target-dir", "target"]
    if not pinned:
        subprocess.run([*cargo, "--locked", "--offline"], cwd=app, check=True)
    else:
        # Give the local Git commit a repeatable ID, independent of the checkout date.
        dates = dict(os.environ, GIT_AUTHOR_DATE="@1000000000 +0000",
                     GIT_COMMITTER_DATE="@1000000000 +0000")

        def git(*args):
            return subprocess.check_output(["git", *args], cwd=repo, text=True, env=dates).strip()

        git("init", "--object-format=sha1", "-q")
        git("add", "security")
        git("-c", "user.name=Example", "-c", "user.email=example@example.invalid",
            "commit", "--no-gpg-sign", "-qm", "Cylor client snapshot")
        rev = git("rev-parse", "HEAD")
        print("Local Git snapshot", rev)
        # Cargo needs to fetch file://. Isolate that cache and supply all registry
        # sources from the locked path build so it needs no remote registry.
        config = subprocess.check_output(["cargo", "vendor", "--locked", "--offline", "vendor"],
                                         cwd=app)
        home = app / ".cargo"
        home.mkdir()
        (home / "config.toml").write_bytes(config)
        dependency = f'git = "{repo.as_uri()}", rev = "{rev}"'
        manifest.write_text(manifest.read_text().replace(path, dependency))
        subprocess.run(cargo, cwd=app, check=True, env=dict(os.environ, CARGO_HOME=str(home)))
        if f"?rev={rev}#{rev}" not in (app / "Cargo.lock").read_text():
            raise AssertionError("Cargo did not resolve the pinned Git dependency")
    return app / "target" / host / "debug/cylor-example"


class Example(ClientCase):
    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.path_app = build(cls.base / "path", False)
        cls.git_app = build(cls.base / "git", True)

    def online(self, args, work, service, reader, interrupt, fail_recovery):
        relay = work / "clients"
        online = [*args, work, str(service.principal), str(service.generation), str(reader.number)]
        with socket.socket(socket.AF_UNIX) as listener:
            listener.bind(str(relay))
            listener.listen()
            listener.settimeout(120)
            with subprocess.Popen(online, cwd=work, env={"PATH": ""}, stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE) as app:
                try:
                    app.stdin.write(service.token + reader.token)
                    app.stdin.flush()

                    def request(op, lose=False):
                        connection, _ = listener.accept()
                        with connection:
                            return forward(connection, service.run_dir / "clients", op, lose)

                    def unresolved():
                        _, error = app.communicate(timeout=15)
                        self.assertNotEqual(app.returncode, 0)
                        self.assertTrue(b"code: Uncertain, may_have_changed: true" in error,
                                        "recovery failure lost the original write uncertainty")

                    # Enforce the complete sequence, including recovery reads. Never
                    # forward an extra write, even when the preceding reply was lost.
                    signature = request("plain", interrupt)
                    self.assertEqual(self.branch(), "1")
                    package = request("publish", interrupt)
                    self.assertEqual(self.branch(), "2")
                    if interrupt:
                        request("read", fail_recovery == "read")
                        if fail_recovery == "read":
                            return unresolved()
                    request("publish")
                    request("publish")
                    request("read")
                    request("checkpoint")
                    self.assertEqual(request("receive", interrupt), b"linked\n")
                    if interrupt:
                        request("checkpoint", fail_recovery == "checkpoint")
                        if fail_recovery == "checkpoint":
                            return unresolved()
                    self.assertEqual(request("receive"), b"bridged\n")
                    request("checkpoint")
                    output, _ = app.communicate(timeout=15)
                    self.assertEqual(app.returncode, 0)
                    listener.setblocking(False)
                    with self.assertRaises(BlockingIOError):
                        listener.accept()
                finally:
                    if app.poll() is None:
                        app.kill()
        relay.unlink()
        return output, signature, package

    def run_example(self, program, interrupt, fail_recovery=None):
        service = self.start()
        reader = self.reader(1, "compact")
        args = [program, REF, service.verifier.key.hex()]
        work = self.base / (self.id().split(".")[-1] + "-example")
        work.mkdir()
        saved = work / "saved"
        # No Python or Cargo on the application's PATH. Both executables are absolute.
        result = self.online(args, work, service, reader, interrupt, fail_recovery)
        if fail_recovery:
            self.assertIsNone(result)
            self.assertEqual(self.branch(), "2" if fail_recovery == "read" else "4")
            self.assertIsNotNone(service.read(0))
            self.assertEqual(service.checkpoint(reader).version, int(fail_recovery == "checkpoint"))
            return
        output, signature, package = result
        lines = ["reader count 3, verified prefix 1, gaps [1..2], conflicts 0"]
        if interrupt:
            lines[:0] = ["plain uncertain, count as spent and do not retry",
                         "publish uncertain, authenticated stored index 0",
                         "receive uncertain, checkpoint confirms index 0"]
        self.assertTrue(output == ("\n".join(lines) + "\n").encode(), "unexpected online results")
        print(*lines, sep="\n")
        self.assertEqual(self.branch(), "4")
        self.assertEqual(package, b"package " + (saved / "0").read_bytes().hex().encode() + b"\n")
        self.assertEqual(signature.split()[0], b"signature")
        detached = bytes.fromhex(signature.split()[1].decode())
        self.assertEqual((saved / "signature").exists(), not interrupt)
        if not interrupt:
            self.assertEqual((saved / "signature").read_bytes(), detached)
        records = []
        for k, doc in enumerate((b"", b"entry\0one", b"\xfftwo")):
            record = api.Record(doc, (saved / str(k)).read_bytes())
            entry = self.model.inspect(record)
            self.assertEqual(entry.after.ordinal, k + 1)
            self.assertEqual(service.read(k), api.Row(record.package, entry.skip))
            records.append(record)
        skip = (saved / "skip").read_bytes()
        self.assertEqual(skip, service.read(1).skip)
        head = (saved / "head").read_bytes()
        self.assertEqual(service.checkpoint(reader),
                         api.Checkpoint(2, 3, head, 4, 1, None, ((1, 2),), 1, 0))

        self.assertEqual(self.control("stop"), "stopped")
        self.kill()
        print("Service stopped")
        result = subprocess.run(args, cwd=work, env={"PATH": ""}, stdin=subprocess.DEVNULL,
                                capture_output=True, check=True, timeout=120)
        lines = ["no detached signature to verify" if interrupt else "offline address [0]",
                 "endpoint 2, comparison agree"]
        self.assertEqual(result.stdout.decode().splitlines(), lines)
        print(*lines, sep="\n")
        v = service.verifier
        self.assertEqual(v.verify(bytes(4), detached), (0,))
        self.assertEqual(self.endpoint(v, self.model, records[2]).after.commitment, head)
        self.assertEqual(v.compare(records[0], records[2], skip), "agree")

    def test_path(self):
        self.run_example(self.path_app, False)

    def test_git(self):
        self.run_example(self.git_app, False)

    def test_interrupted(self):
        self.run_example(self.git_app, True)

    def test_unresolved_publication(self):
        self.run_example(self.path_app, True, "read")

    def test_unresolved_receive(self):
        self.run_example(self.git_app, True, "checkpoint")
