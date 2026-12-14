"""Run only in the disposable container built by ../test-postgres-accounts."""
import errno
import grp
import os
import pwd
import shutil
import socket
import stat
import subprocess
import sys
import unittest

import test_postgres as pg
from history import History, Record


def account(name):
    """Drop the supervisor's uid, primary group and supplementary groups."""
    gid = pwd.getpwnam(name).pw_gid
    return dict(user=name, group=gid, extra_groups=os.getgrouplist(name, gid))


def request_as(user, path, *words):
    # Pass the request, including any tokens, through a pipe.
    result = subprocess.run([sys.executable, "-B", __file__, "request", path],
                            input=pg.line(*words) + "\n", stdout=subprocess.PIPE,
                            text=True, timeout=130, check=True, **account(user))
    return result.stdout


class PeerCluster(pg.Cluster):
    account = account("postgres")
    replication = ""
    databases = ("cylor",)
    database = "cylor"
    # Everyone can reach PostgreSQL. The peer rules decide who may log in.
    socket_mode = "0777"

    def __init__(self, base):
        base.chmod(0o711)
        super().__init__(base / "pg")
        self.base.mkdir(mode=0o711)
        shutil.chown(self.base, "postgres", "postgres")

    def conninfo(self, user):
        return f"host={self.base} dbname={self.database} user={user}"

    def create(self):
        print(self.run("postgres", "--version").strip(), flush=True)
        self.run("initdb", "-D", self.data, "--auth-local=peer", "--auth-host=reject",
                 "--no-instructions", "-E", "UTF8", "--locale=C")
        names = ",".join(self.databases)
        (self.data / "pg_hba.conf").write_text(f"""\
local all   postgres      peer
local {names} cylor_owner   peer
local {names} cylor_signer  peer map=service
{self.replication}local all   all           reject
""")
        (self.data / "pg_ident.conf").write_text("service cylor_service cylor_signer\n")
        self.start()
        self.sql("CREATE ROLE cylor_owner LOGIN", db="postgres")
        self.sql("CREATE ROLE cylor_signer LOGIN", db="postgres")
        for self.database in self.databases:
            self.sql(f"CREATE DATABASE {self.database} OWNER cylor_owner", db="postgres")
            subprocess.run([self.bin / "psql", "-Xqw", self.conninfo("cylor_owner"),
                            "-v", "ON_ERROR_STOP=1", "-v", "signer=cylor_signer", "-f", pg.SCHEMA],
                           check=True, **account("cylor_owner"))
        self.database = self.databases[0]

    def sql(self, statement, db=None):
        return super().sql(statement, db or self.database)


class PeerCase(pg.PostgresCase):
    cluster_type = PeerCluster
    service_account = account("cylor_service")

    def setUp(self):
        super().setUp()
        state = self.base / (self.dir.name + "-state")
        state.mkdir(mode=0o700)
        shutil.chown(state, "cylor_service", "cylor_service")
        self.dir = state / "root"
        shutil.chown(self.run_dir, "cylor_service", "cylor_clients")
        self.run_dir.chmod(0o2710)

    def client(self, owner, *words):
        return request_as("cylor_client", self.run_dir / "clients", *owner, *words)


class Accounts(PeerCase, pg.PostgresBackend):
    def test_contract(self):
        # One process opens both connections and injects administrative faults.
        # Only the DBA may do this. The service login never gets that power.
        dba = self.cluster.conninfo("postgres")
        self.check_contract(dba + " options='-c role=cylor_signer'", dba, **account("postgres"))

    def sql_as(self, user, role, sql, error=None):
        result = subprocess.run([self.cluster.bin / "psql", "-XAtw", "-v", "ON_ERROR_STOP=1",
                                 self.cluster.conninfo(role), "-c", sql],
                                capture_output=True, text=True, timeout=15, **account(user))
        if error:
            self.assertNotEqual(result.returncode, 0, (user, role, sql))
            self.assertIn(error, result.stderr)
        else:
            self.assertEqual(result.returncode, 0, result.stderr)
            return result.stdout.strip()

    def test_permissions(self):
        clients, control = self.run_dir / "clients", self.run_dir / "control"
        key, _, first = self.spawn("cylorService", "create", 0, 1)
        owner = self.owner(first)
        self.assertEqual(self.control("status"), "live 1 0")
        self.assertEqual(request_as("cylor_service", control, "status"), "live 1 0")
        publication = self.client(owner, "publish", pg.APP, 0, pg.DOC)
        self.assertTrue(publication.startswith("package "), publication)
        package = bytes.fromhex(publication[8:])
        history = History(bytes.fromhex(key.removeprefix("key ")), pg.APP)
        self.assertEqual(history.inspect(Record(pg.DOC, package)).k, 0)

        for path, mode, group in [(self.run_dir, 0o2710, "cylor_clients"),
                                  (clients, 0o660, "cylor_clients"),
                                  (control, 0o600, "cylor_clients"),
                                  (self.dir, 0o700, "cylor_service")]:
            info = path.stat()
            self.assertEqual(info.st_uid, pwd.getpwnam("cylor_service").pw_uid)
            self.assertEqual(info.st_gid, grp.getgrnam(group).gr_gid)
            self.assertEqual(stat.S_IMODE(info.st_mode), mode)
        for user, paths in [("cylor_client", [control, self.dir]),
                            ("outsider", [clients, control, self.dir]),
                            ("cylor_owner", [clients, control, self.dir])]:
            for path in paths:
                action = "chdir" if path == self.dir else "connect"
                subprocess.run([sys.executable, "-B", __file__, "denied", action, path],
                               timeout=10, check=True, **account(user))
        print("ok    client reaches only clients, outsider and schema owner reach neither socket",
              flush=True)

        # Match each rejection so an unavailable server cannot pass the test.
        for user in ["cylor_client", "outsider", "cylor_owner", "postgres"]:
            self.sql_as(user, "cylor_signer", "SELECT 1", "Peer authentication failed")
        for user in ["cylor_client", "outsider"]:
            self.sql_as(user, user, "SELECT 1", "pg_hba.conf rejects connection")
        for user in ["cylor_client", "outsider", "cylor_service"]:
            for role in ["postgres", "cylor_owner"]:
                self.sql_as(user, role, "SELECT 1", "Peer authentication failed")
        print("ok    only cylor_service logs in as cylor_signer, clients have no database login",
              flush=True)

        def signer(sql, error=None):
            return self.sql_as("cylor_service", "cylor_signer", sql, error)

        self.assertEqual(signer("SELECT session_user, current_user"), "cylor_signer|cylor_signer")
        self.assertEqual(signer("SELECT pg_get_userbyid(nspowner) FROM pg_namespace "
                                "WHERE nspname = 'cylor'"), "cylor_owner")
        self.assertEqual(signer("SELECT encode(package, 'hex') FROM cylor.publication "
                                "JOIN cylor.application USING (app_id) WHERE root_id = "
                                f"decode('{history.root.hex()}', 'hex')"), package.hex())
        signer("CREATE TABLE cylor.extra (x integer)", "permission denied for schema cylor")
        signer("ALTER TABLE cylor.publication DISABLE TRIGGER publication_rows",
               "must be owner of table publication")
        for sql in ["DELETE FROM cylor.publication", "UPDATE cylor.publication SET package = ''",
                    "TRUNCATE cylor.publication"]:
            signer(sql, "permission denied for table publication")
        print("ok    signer cannot change the schema, disable the guard or rewrite publications",
              flush=True)


if __name__ == "__main__":
    if sys.argv[1:2] == ["request"]:
        sys.stdout.write(pg.send(sys.argv[2], sys.stdin.buffer.read()))
    elif sys.argv[1:2] == ["denied"]:
        action, target = sys.argv[2:]
        try:
            if action == "chdir":
                os.chdir(target)
            else:
                with socket.socket(socket.AF_UNIX) as sock:
                    sock.connect(target)
        except PermissionError as error:
            if error.errno != errno.EACCES:
                raise
        else:
            raise AssertionError(f"unexpected access to {target}")
    else:
        unittest.main(verbosity=2)
