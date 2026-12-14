use super::{client, drain_request, with_peer};
use crate::{
    Bridge, Checkpoint, Code, Error, Index, MAX_BRIDGE_BYTES, Number, Reader, ReaderMode,
    ReceiveOptions, Received, Record, Result, Service, Verifier, wire,
};
use std::fs;
use std::io::{ErrorKind, Write};
use std::os::unix::fs::symlink;
use std::os::unix::net::UnixListener;
use tempfile::tempdir;

fn reader(mode: ReaderMode) -> Reader {
    Reader::new(Number::MAX, &[0x55; 32], mode).unwrap()
}

fn checkpoint(raw: &str, mode: ReaderMode, budget: usize) -> Result<Checkpoint> {
    with_peer(
        |mut socket| {
            drain_request(&socket);
            socket.write_all(raw.as_bytes()).unwrap();
        },
        |service| {
            service
                .with_max_checkpoint_bytes(budget)?
                .checkpoint(&reader(mode))
        },
    )
}

#[test]
fn whole_checkpoint_including_lf_must_fit() {
    // Signed indexes 2, 5, 6 and 8, plus three conflicts.
    let line = format!("checkpoint 7 9 {} 12 0 2 3:5,7:8 4 3\n", "af".repeat(64));
    let read = |budget| checkpoint(&line, ReaderMode::Archive, budget);
    let cp = read(line.len()).unwrap();
    let i = |x: u8| Index::try_from(x).unwrap();
    let n = |x: u8| Number::try_from(x).unwrap();
    assert_eq!(
        cp,
        Checkpoint {
            version: n(7),
            count: n(9),
            commitment: [0xaf; 64],
            next_ordinal: n(12),
            verified_prefix: n(0),
            adopted: Some(i(2)),
            gaps: vec![i(3)..i(5), i(7)..i(8)],
            retained: n(4),
            conflicts: n(3),
        }
    );
    assert!(!cp.complete());
    assert_eq!(read(line.len() - 1), Err(Error::new(Code::CheckpointLimit)));
    assert_eq!(
        checkpoint(&line, ReaderMode::Compact, line.len()),
        Err(Error::new(Code::Uncertain))
    );
}

#[test]
fn reject_inconsistent_or_malformed_checkpoints() {
    let hash = "af".repeat(64);
    let read = |fields: &str| {
        let line = format!("checkpoint {}\n", fields.replace('H', &hash));
        checkpoint(&line, ReaderMode::Compact, line.len())
    };
    assert!(read("0 0 H 0 0 - - 0 0").unwrap().complete());
    assert!(read("4 3 H 512 3 - - 1 1").unwrap().complete());
    assert!(!read("2 5 H 5 0 - 0:2,3:4 1 0").unwrap().complete());
    for bad in [
        "0 0 H 1 0 - - 0 0",
        "0 0 H 0 0 - - 1 0",
        "3 3 H 2 3 - - 1 0",
        "3 3 H 513 3 - - 1 0",
        "3 3 H 3 2 - - 1 0",
        "3 3 H 3 3 - - 3 0",
        "2 3 H 3 3 - 1:2 1 0",
        "2 3 H 3 1 - 1:3 1 0",
        "3 3 H 3 1 - 1:1 1 0",
        "2 3 H 3 1 - 2:1 1 0",
        "3 5 H 5 1 - 1:2,2:3 1 0",
        "2 5 H 5 1 - 1:3,2:3 1 0",
        "3 5 H 5 1 - 3:4,1:2 1 0",
        "2 3 H 3 1 - 1:2, 1 0",
        "2 3 H 3 1 - 1:2:3 1 0",
        "2 3 H 3 1 - 1 1 0",
        "2 3 H 3 1 - 01:2 1 0",
        "3 3 H 3 0 0 - 1 0",
        "0 3 H 3 0 3 - 0 0",
        "1 3 H 3 0 1 1:2 1 0",
        "2 3 H 3 1 1 - 1 0",
        "2 3 H 3 1 - 1:2 1 1",
        "02 3 H 3 1 - 1:2 1 0",
        "2 3 H 3 1 - 1:2 1 -1",
        "2 3 H 3 1 - 1:2 1",
        "2 3 H 3 1 - 1:2 1 0 extra",
        "2 3 00 3 1 - 1:2 1 0",
        &format!("0 1 H 1 1 - - 1 {}", Number::MAX),
    ] {
        assert_eq!(read(bad), Err(Error::new(Code::Uncertain)), "{bad}");
    }
}

#[test]
fn count_can_exceed_the_last_index() {
    let mut key = vec![0; 133 + 16 * 132];
    key[3] = 3;
    key[4] = 255;
    for block in key[133..].chunks_exact_mut(132) {
        block[3] = 6;
    }
    let capacity = Number::power_of_two(384);
    let last = Index::MAX;
    let line = format!(
        "checkpoint 1 {capacity} {} {capacity} 0 - 0:{last} 1 0\n",
        "00".repeat(64)
    );
    let cp = with_peer(
        |mut socket| {
            drain_request(&socket);
            socket.write_all(line.as_bytes()).unwrap();
        },
        |mut service| {
            service.verifier = Verifier::new("unused", &key, b"", b"").unwrap();
            service.checkpoint(&reader(ReaderMode::Archive)).unwrap()
        },
    );
    assert_eq!((cp.count, cp.next_ordinal), (capacity, capacity));
    assert_eq!(cp.gaps, vec![Index::MIN..last]);
}

fn verifier(service: &mut Service, reply: &str) {
    let path = service.run_dir().join("verifier");
    // Keep the executable read-only while other tests spawn verifiers.
    if !path.exists() {
        symlink(fs::canonicalize("tests/verifier.sh").unwrap(), &path).unwrap();
    }
    fs::write(
        path.with_extension("body"),
        format!("cat >/dev/null\necho '{reply}'\n"),
    )
    .unwrap();
    service.verifier.executable = path;
}

#[test]
fn rejected_local_checks_do_not_connect() {
    let dir = tempdir().unwrap();
    let listener = UnixListener::bind(dir.path().join("clients")).unwrap();
    listener.set_nonblocking(true).unwrap();
    let mut service = client(dir.path());
    let reader = reader(ReaderMode::Compact);
    let record = Record {
        document: b"",
        package: b"",
    };
    let receive = |s: &Service, bridge: Bridge<'_>| {
        s.receive(&reader, record, bridge, ReceiveOptions::default())
    };
    assert_eq!(
        receive(&service, Some(&vec![0; MAX_BRIDGE_BYTES + 1])),
        Err(Error::new(Code::InvalidArgument))
    );
    for (reply, code) in [
        ("invalid", Code::Invalid),
        ("impossible", Code::Impossible),
        ("verified", Code::VerifierFailure),
    ] {
        verifier(&mut service, reply);
        assert_eq!(receive(&service, None), Err(Error::new(code)));
    }
    assert_eq!(listener.accept().unwrap_err().kind(), ErrorKind::WouldBlock);
}

fn receive(
    reply: &str,
    index: u8,
    bridge: Bridge<'_>,
    adopt: bool,
    require_full: bool,
) -> Result<Received> {
    with_peer(
        |mut socket| {
            drain_request(&socket);
            socket.write_all(reply.as_bytes()).unwrap();
        },
        |mut service| {
            let mut package = vec![0; service.verifier.layout().package_len()];
            package[47] = index;
            package[116] = index;
            let hash = wire::bytes(&[0; 64]);
            verifier(
                &mut service,
                &format!("verified {index} {hash} {hash} {index}"),
            );
            service.receive(
                &reader(ReaderMode::Compact),
                Record {
                    document: b"",
                    package: &package,
                },
                bridge,
                ReceiveOptions {
                    adopt,
                    require_full,
                },
            )
        },
    )
}

#[test]
fn reader_verdicts_and_possible_writes() {
    use Code::*;
    for code in [
        Invalid,
        Impossible,
        Authentic,
        Gap,
        BadBridge,
        Incomplete,
        AdoptionError,
        Stale,
        Old,
        ArchiveLimit,
        Conflict,
        Halted,
    ] {
        let result = receive(&format!("{}\n", code.as_str()), 1, None, false, false);
        assert_eq!(
            result,
            Err(Error {
                code,
                may_have_changed: matches!(code, Conflict | Halted)
            })
        );
    }
}

#[test]
fn a_success_must_fit_the_inspected_index_bridge_and_options() {
    let entry = Some([0u8; 68].as_slice());
    assert_eq!(
        receive("linked\n", 0, Some(&[]), false, true),
        Ok(Received::Linked)
    );
    assert_eq!(
        receive("bridged\n", 1, entry, false, false),
        Ok(Received::Bridged)
    );
    assert_eq!(
        receive("adopted\n", 1, None, true, false),
        Ok(Received::Adopted)
    );
    for (reply, index, bridge, adopt, full) in [
        ("linked", 1, None, false, false),
        ("linked extra\n", 1, None, false, false),
        ("linked\n", 1, entry, false, false),
        ("linked\n", 1, None, true, false),
        ("adopted\n", 0, None, true, false),
        ("adopted\n", 1, Some(&[]), true, false),
        ("adopted\n", 1, None, false, false),
        ("adopted\n", 1, None, true, true),
        ("bridged\n", 1, None, false, false),
        ("bridged\n", 1, Some(&[]), false, false),
        ("bridged\n", 1, Some(b"x"), false, false),
        ("bridged\n", 1, Some(&[0; 136]), false, false),
        ("bridged\n", 1, entry, true, false),
        ("bridged\n", 1, entry, false, true),
    ] {
        assert_eq!(
            receive(reply, index, bridge, adopt, full),
            Err(Error::new(Code::Uncertain).after_write())
        );
    }
}
