//! Exercise the real process boundary with synthetic layouts and a test executable.
use cylor_client::*;
use std::fs;
use std::os::unix::fs::symlink;
use std::time::{Duration, Instant};
use tempfile::{TempDir, tempdir};

fn key(profile: u8, blocks: usize, oid: u8) -> Vec<u8> {
    let mut key = vec![0; 133 + blocks * 132];
    key[3] = 3;
    key[4] = profile;
    for block in key[133..].chunks_exact_mut(132) {
        block[3] = oid;
    }
    key
}

fn script(body: &str) -> (TempDir, Verifier) {
    let dir = tempdir().unwrap();
    let path = dir.path().join("test verifier");
    // A concurrent child can briefly inherit a writable file descriptor,
    // causing ETXTBSY if another test tries to execute that file.
    symlink(fs::canonicalize("tests/verifier.sh").unwrap(), &path).unwrap();
    fs::write(path.with_extension("body"), body).unwrap();
    let v = Verifier::new(path, &key(0, 1, 4), b"\0\xff", b"app").unwrap();
    (dir, v)
}

fn replies() -> (TempDir, Verifier) {
    script("cat >/dev/null\ncat \"$0.reply\"")
}

fn reply(v: &Verifier, raw: impl AsRef<[u8]>) {
    fs::write(v.executable().with_extension("reply"), raw).unwrap();
}

fn fails(result: Result<impl std::fmt::Debug>, code: Code) {
    assert_eq!(result.unwrap_err(), Error::new(code));
}

#[test]
fn one_request_per_verdict_with_exact_pins_and_bytes() {
    let (dir, v) = script(
        r#"printf '%s\n' "$@" >> "$0.args"
cat >> "$0.requests"
cat "$0.reply""#,
    );
    let left = Record {
        document: b"\x0a",
        package: b"\xab",
    };
    let right = Record {
        document: b"",
        package: b"\x00",
    };
    reply(&v, "invalid\n");
    fails(v.verify(b"", b""), Code::Invalid);
    fails(v.inspect(left), Code::Invalid);
    reply(&v, "impossible\n");
    fails(v.inspect(right), Code::Impossible);
    reply(&v, "inconclusive\n");
    fails(v.compare(left, right, None), Code::Inconclusive);
    reply(&v, "conflict\n");
    fails(v.compare(left, right, Some(&[])), Code::Conflict);
    reply(&v, "agree\n");
    v.compare(left, right, Some(b"\0\xff")).unwrap();
    let saved = |name| fs::read_to_string(dir.path().join(name)).unwrap();
    assert_eq!(
        saved("test verifier.args"),
        format!("offline\n{}\n", hex::encode(v.key())).repeat(6)
    );
    assert_eq!(
        saved("test verifier.requests"),
        concat!(
            "verify 00ff - -\n",
            "inspect 617070 0a ab\n",
            "inspect 617070 - 00\n",
            "compare 617070 0a ab - 00 -\n",
            "compare 617070 0a ab - 00 .\n",
            "compare 617070 0a ab - 00 00ff\n",
        )
    );
}

#[test]
fn malformed_or_inconsistent_verdicts_fail_closed() {
    let (_dir, v) = replies();
    let signature = vec![0; v.layout().signature_len()];
    let record = Record {
        document: b"",
        package: &[],
    };
    for raw in [
        "",
        "valid 0",
        "valid 0\ninvalid\n",
        "valid 1\n",
        "valid 0/0\n",
        "valid 00\n",
        "valid +0\n",
        "valid 512\n",
        "valid 0/\n",
        "valid  0\n",
        "invalid extra\n",
        "valid 0\r\n",
        "impossible\n",
        "conflict\n",
    ] {
        reply(&v, raw);
        fails(v.verify(b"", &signature), Code::VerifierFailure);
    }
    reply(&v, "valid 0\n");
    assert_eq!(v.verify(b"", &signature).unwrap(), [0]);
    fails(v.verify(b"", &signature[1..]), Code::VerifierFailure);
    for raw in [
        "valid 0\n",
        "agree",
        "unknown\n",
        "verified 0 00 00 1\n",
        "conflict extra\n",
        "impossible extra\n",
        "agree\nagree\n",
    ] {
        reply(&v, raw);
        fails(v.inspect(record), Code::VerifierFailure);
        fails(v.compare(record, record, None), Code::VerifierFailure);
    }
    reply(&v, b"invalid\xff\n");
    fails(v.inspect(record), Code::VerifierFailure);
    reply(&v, "invalid\n");
    fails(v.compare(record, record, None), Code::VerifierFailure);
    reply(&v, vec![b'x'; 1_048_576]);
    fails(v.verify(b"", &signature), Code::VerifierFailure);
}

#[test]
fn check_every_endpoint_field_and_the_index_order() {
    let (_dir, v) = replies();
    let mut package = vec![0; v.layout().package_len()];
    package[47] = 2;
    package[48..112].fill(0xab);
    package[116] = 4;
    let record = Record {
        document: b"",
        package: &package,
    };
    let before = "ab".repeat(64);
    let after = "cd".repeat(64);
    let good = format!("verified 2 {before} {after} 4\n");
    reply(&v, &good);
    assert_eq!(
        v.inspect(record).unwrap(),
        Endpoint {
            index: wire::index("2").unwrap(),
            before: [0xab; 64],
            after: [0xcd; 64],
            ordinal: wire::index("4").unwrap(),
        }
    );
    fails(
        v.inspect(Record {
            package: &[],
            ..record
        }),
        Code::VerifierFailure,
    );
    for bad in [
        good.replace(" 2 ", " 1 "),
        good.replace(" 2 ", " 02 "),
        good.replace(&before, &after),
        good.replace(&after, "cd"),
        good.replace(&after, &after.to_uppercase()),
        good.replace(" 4\n", " 3\n"),
        good.replace(" 4\n", " 4 4\n"),
    ] {
        reply(&v, bad);
        fails(v.inspect(record), Code::VerifierFailure);
    }
    package[47] = 5;
    reply(&v, good.replace(" 2 ", " 5 "));
    fails(
        v.inspect(Record {
            document: b"",
            package: &package,
        }),
        Code::VerifierFailure,
    );
}

#[test]
fn accept_the_longest_verified_line() {
    let (_dir, fake) = replies();
    let v = Verifier::new(fake.executable(), &key(0xff, 16, 6), b"", b"").unwrap();
    let mut package = vec![0xff; v.layout().package_len()];
    for level in package[113..].chunks_mut(9800 + 64 + 16 * 132) {
        level[0] = 0; // 24-bit digit in a big-endian u32
    }
    let max = Index::MAX;
    let c = "ff".repeat(64);
    reply(&v, format!("verified {max} {c} {c} {max}\n"));
    let endpoint = v
        .inspect(Record {
            document: b"",
            package: &package,
        })
        .unwrap();
    assert_eq!((endpoint.index, endpoint.ordinal), (max, max));
}

#[test]
fn reject_out_of_range_arguments_before_starting_the_verifier() {
    let (dir, v) = script("touch \"$0.started\"");
    let large = vec![0; MAX_DOCUMENT_BYTES + 1];
    let package = vec![0; v.layout().package_len() + 1];
    let a = Record {
        document: b"",
        package: &[],
    };
    let b = Record {
        package: &package,
        ..a
    };
    let c = Record {
        document: &large,
        ..a
    };
    fails(v.verify(&large, b""), Code::InvalidArgument);
    fails(v.verify(b"", &package), Code::InvalidArgument);
    fails(v.inspect(b), Code::InvalidArgument);
    fails(v.compare(b, a, None), Code::InvalidArgument);
    fails(v.compare(a, c, None), Code::InvalidArgument);
    fails(v.compare(a, a, Some(&large)), Code::InvalidArgument);
    assert!(!dir.path().join("test verifier.started").exists());
}

#[test]
fn missing_executable_and_unsuccessful_exit_override_verdicts() {
    let (dir, v) = script("cat >/dev/null\nprintf 'invalid\\n'\nexit 1");
    fails(v.verify(b"", b""), Code::VerifierFailure);
    drop(dir);
    fails(v.verify(b"", b""), Code::VerifierFailure);
}

#[test]
fn timeout_covers_blocked_write_read_and_exit_and_reaps_the_child() {
    for body in [
        "exec sleep 10",
        "cat >/dev/null\nprintf 'invalid\\n'\nexec sleep 10",
        "cat >/dev/null\nprintf 'invalid\\n'\nexec >&-\nexec sleep 10",
        // Either delay fits alone. Restarting the clock after writing would
        // incorrectly accept the verdict after the second delay.
        "sleep 0.18\ncat >/dev/null\nprintf 'invalid\\n'\nexec >&-\nexec sleep 0.18",
    ] {
        let (_dir, v) = script(&format!("echo $$ > \"$0.pid\"\n{body}"));
        let timeout = Duration::from_millis(250);
        let v = v.with_timeout(timeout).unwrap();
        let doc = vec![0; MAX_DOCUMENT_BYTES];
        let start = Instant::now();
        fails(v.verify(&doc, b""), Code::VerifierFailure);
        assert!((timeout..Duration::from_secs(3)).contains(&start.elapsed()));
        let pid = fs::read_to_string(v.executable().with_extension("pid")).unwrap();
        assert!(!std::path::Path::new(&format!("/proc/{}", pid.trim())).exists());
    }
}
