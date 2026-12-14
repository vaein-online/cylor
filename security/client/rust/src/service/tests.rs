use super::Operation::*;
use super::*;
use crate::{Number, Verifier};
use std::fs;
use std::io::{BufRead, BufReader, ErrorKind, Read as _, Write};
use std::os::unix::fs::symlink;
use std::os::unix::net::{UnixListener, UnixStream};
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

mod reader;

fn client(dir: &Path) -> Service {
    let mut key = [0; 265];
    key[3] = 3;
    key[136] = 4;
    let verifier = Verifier::new("unused", &key, b"", b"").unwrap();
    Service::new(verifier, dir, Number::MAX, Number::MIN, &[0xab; 32]).unwrap()
}

// Keep the listener open through the entire call so a retry would be visible.
fn with_peer<T>(peer: impl FnOnce(UnixStream) + Send, call: impl FnOnce(Service) -> T) -> T {
    let dir = tempdir().unwrap();
    let listener = UnixListener::bind(dir.path().join("clients")).unwrap();
    let result = thread::scope(|scope| {
        scope.spawn(|| {
            let timeout = Duration::from_secs(5);
            let mut fds = [PollFd::new(&listener, PollFlags::IN)];
            assert_eq!(poll(&mut fds, Some(&timeout.try_into().unwrap())), Ok(1));
            let (stream, _) = listener.accept().unwrap();
            stream.set_read_timeout(Some(timeout)).unwrap();
            stream.set_write_timeout(Some(timeout)).unwrap();
            peer(stream);
        });
        call(client(dir.path()))
    });
    listener.set_nonblocking(true).unwrap();
    assert_eq!(listener.accept().unwrap_err().kind(), ErrorKind::WouldBlock);
    result
}

fn drain_request(stream: &UnixStream) {
    let mut line = Vec::new();
    BufReader::new(stream).read_until(b'\n', &mut line).unwrap();
    assert!(line.ends_with(b"\n"));
}

fn response(op: Operation, raw: &[u8], budget: usize) -> Error {
    with_peer(
        |mut stream| {
            drain_request(&stream);
            stream.write_all(raw).unwrap();
        },
        |client| {
            client
                .with_max_checkpoint_bytes(budget)
                .unwrap()
                .request(op, &[], |_| None::<()>)
                .unwrap_err()
        },
    )
}

#[test]
fn failures_before_send_never_imply_delivery() {
    let dir = tempdir().unwrap();
    let service = client(dir.path());
    assert_eq!(service.read(Index::MIN), Err(UNAVAILABLE));
    assert_eq!(service.plain(b""), Err(UNAVAILABLE));
    assert_eq!(service.publish(Index::MAX, b""), Err(UNAVAILABLE));
    let path = dir.path().join("clients");
    let listener = UnixListener::bind(&path).unwrap();
    net::listen(&listener, 0).unwrap();
    let _queued = UnixStream::connect(path).unwrap();
    // A blocking connect would hang on this full listen queue.
    assert_eq!(service.exchange(Publish, b"request\n"), Err(UNAVAILABLE));
    assert_eq!(
        service.request(Plain, &["two fields"], |_| Some(())),
        Err(Error::new(Code::InvalidArgument))
    );
}

#[test]
fn oversized_documents_never_connect() {
    let dir = tempdir().unwrap();
    let mut service = client(dir.path());
    service.verifier.timeout = Duration::from_millis(500);
    let listener = UnixListener::bind(dir.path().join("clients")).unwrap();
    let document = vec![0; crate::MAX_DOCUMENT_BYTES + 1];
    let invalid = Err(Error::new(Code::InvalidArgument));
    assert_eq!(service.plain(&document), invalid);
    assert_eq!(service.publish(Index::MAX, &document), invalid);
    listener.set_nonblocking(true).unwrap();
    assert_eq!(listener.accept().unwrap_err().kind(), ErrorKind::WouldBlock);
}

#[test]
fn publish_sends_the_full_index_and_preserves_a_refusal() {
    let result = with_peer(
        |mut stream| {
            let mut line = String::new();
            BufReader::new(&stream).read_line(&mut line).unwrap();
            assert!(line.ends_with(&format!(" publish - {} 00ff\n", Index::MAX)));
            stream.write_all(b"refused\n").unwrap();
        },
        |service| service.publish(Index::MAX, b"\0\xff"),
    );
    assert_eq!(result, Err(Error::new(Code::Refused)));
}

#[test]
fn writes_check_the_reply_before_running_the_verifier() {
    let dir = tempdir().unwrap();
    let layout = client(dir.path()).verifier.layout;
    let signature = "ab".repeat(layout.signature_len());
    let package = "00".repeat(layout.package_len());
    let check = |op, reply: &str, code| {
        let result = with_peer(
            |mut stream| {
                drain_request(&stream);
                stream.write_all(reply.as_bytes()).unwrap();
            },
            |service| match op {
                Plain => service.plain(b""),
                Publish => service.publish(Index::MIN, b""),
                _ => unreachable!(),
            },
        );
        assert_eq!(result, Err(Error::new(code).after_write()));
    };
    for op in [Plain, Publish] {
        for raw in ["", "signature 00\n", "package 00\n", "invalid\n", "none\n"] {
            check(op, raw, Code::Uncertain);
        }
    }
    check(
        Plain,
        &format!("signature {signature} extra\n"),
        Code::Uncertain,
    );
    check(
        Plain,
        &format!("signature {}\n", signature.to_uppercase()),
        Code::Uncertain,
    );
    check(
        Publish,
        &format!("package ff{}\n", &package[2..]),
        Code::Uncertain,
    );
    check(Publish, &format!("signature {package}\n"), Code::Uncertain);
    // A full, correctly framed response reaches the unavailable executable.
    check(
        Plain,
        &format!("signature {signature}\n"),
        Code::VerifierFailure,
    );
    check(
        Publish,
        &format!("package {package}\n"),
        Code::VerifierFailure,
    );
}

#[test]
fn verification_has_a_fresh_timeout_and_preserves_negative_verdicts() {
    let dir = tempdir().unwrap();
    let verifier = dir.path().join("verifier");
    symlink(fs::canonicalize("tests/verifier.sh").unwrap(), &verifier).unwrap();
    fs::write(
        verifier.with_extension("body"),
        r#"read -r op pin doc data
case "$op" in
    verify) sleep 0.6 && echo 'valid 0' ;;
    inspect) echo impossible ;;
esac
"#,
    )
    .unwrap();
    let layout = client(dir.path()).verifier.layout;
    let signature = vec![0; layout.signature_len()];
    let result = with_peer(
        |mut stream| {
            drain_request(&stream);
            thread::sleep(Duration::from_millis(600));
            writeln!(stream, "signature {}", hex::encode(&signature)).unwrap();
        },
        |mut service| {
            service.verifier.executable = verifier.clone();
            service.verifier.timeout = Duration::from_secs(1);
            service.plain(b"")
        },
    );
    assert_eq!(result.unwrap(), signature);

    let result = with_peer(
        |mut stream| {
            drain_request(&stream);
            writeln!(stream, "package {}", "00".repeat(layout.package_len())).unwrap();
        },
        |mut service| {
            service.verifier.executable = verifier;
            service.publish(Index::MIN, b"")
        },
    );
    assert_eq!(result, Err(Error::new(Code::Impossible).after_write()));
}

#[test]
fn only_legal_rejections_are_definitive() {
    for op in [Read, Checkpoint, Receive, Plain, Publish] {
        let writing = matches!(op, Receive | Plain | Publish);
        let error = |code, changed| Error {
            code,
            may_have_changed: changed,
        };
        let uncertain = error(Code::Uncertain, writing);
        let check = |raw: &str, expected| {
            assert_eq!(
                response(op, raw.as_bytes(), MAX_REPLY_BYTES),
                expected,
                "{} {raw:?}",
                op.verb()
            );
        };
        for code in [Code::Stopped, Code::Retired, Code::Busy, Code::Refused] {
            check(&format!("{}\n", code.as_str()), Error::new(code));
        }
        check("halted\n", error(Code::Halted, writing));
        check("error unknown request\n", Error::new(Code::ServiceError));
        for (code, allowed) in [
            (Code::Exhausted, matches!(op, Plain | Publish)),
            (Code::ArchiveLimit, matches!(op, Checkpoint | Receive)),
            (Code::Conflict, matches!(op, Publish | Receive)),
            (Code::BadBridge, op == Receive),
        ] {
            let expected = if allowed {
                error(code, code == Code::Conflict && op == Receive)
            } else {
                uncertain
            };
            check(&format!("{}\n", code.as_str()), expected);
        }
        for raw in [
            "",
            "refused",
            "refused\nextra\n",
            "error\n",
            "busy now\n",
            "unknown\n",
        ] {
            check(raw, uncertain);
        }
    }
}

#[test]
fn lf_counts_and_only_checkpoint_uses_the_custom_budget() {
    let mut line = b"error ".to_vec();
    line.resize(MAX_REPLY_BYTES - 1, b'x');
    line.push(b'\n');
    assert_eq!(response(Read, &line, 1), Error::new(Code::ServiceError));
    assert_eq!(
        response(Checkpoint, &line, line.len()),
        Error::new(Code::ServiceError)
    );
    assert_eq!(
        response(Checkpoint, &line, line.len() - 1),
        Error::new(Code::CheckpointLimit)
    );
    line.insert(6, b'x');
    assert_eq!(
        response(Checkpoint, &line, line.len()),
        Error::new(Code::ServiceError)
    );
    assert_eq!(
        response(Read, &line, usize::MAX),
        Error::new(Code::Uncertain)
    );
    assert_eq!(
        response(Plain, &line, usize::MAX),
        Error::new(Code::Uncertain).after_write()
    );
}

#[test]
fn partial_send_to_a_stalled_peer_is_uncertain() {
    let dir = tempdir().unwrap();
    let listener = UnixListener::bind(dir.path().join("clients")).unwrap();
    let socket = connect(dir.path()).unwrap();
    let (mut peer, _) = listener.accept().unwrap();
    net::sockopt::set_socket_send_buffer_size(&socket, 4096).unwrap();
    let data = vec![b'x'; 1 << 20];
    let deadline = Instant::now() + Duration::from_millis(150);
    let outcome = send_request(
        &socket,
        &data,
        deadline,
        Publish.possible_write(Code::Uncertain),
    );
    drop(socket);
    assert_eq!(outcome, Err(Error::new(Code::Uncertain).after_write()));
    assert!(Instant::now() >= deadline);
    let mut received = Vec::new();
    peer.read_to_end(&mut received).unwrap();
    assert!((1..data.len()).contains(&received.len()));
}

#[test]
fn a_complete_line_still_needs_eof() {
    let result = with_peer(
        |mut stream| {
            drain_request(&stream);
            stream.write_all(b"none\n").unwrap();
            // Keep our end open until the client times out and closes.
            assert_eq!(stream.read_to_end(&mut Vec::new()).unwrap(), 0);
        },
        |mut service| {
            service.verifier.timeout = Duration::from_millis(150);
            service.read(Index::MIN)
        },
    );
    assert_eq!(result, Err(Error::new(Code::Uncertain)));
}

#[test]
fn trickling_a_valid_reply_cannot_extend_the_deadline() {
    let result = with_peer(
        |mut stream| {
            drain_request(&stream);
            for byte in b"none\n" {
                if stream.write_all(&[*byte]).is_err() {
                    break;
                }
                thread::sleep(Duration::from_millis(80));
            }
        },
        |mut service| {
            service.verifier.timeout = Duration::from_millis(200);
            service.read(Index::MIN)
        },
    );
    assert_eq!(result, Err(Error::new(Code::Uncertain)));
}

#[test]
fn finishing_a_large_send_does_not_restart_the_reply_timer() {
    let document = "00".repeat(crate::MAX_DOCUMENT_BYTES);
    let result = with_peer(
        |mut stream| {
            // Hold back both transfers for less than one timeout each.
            thread::sleep(Duration::from_millis(300));
            drain_request(&stream);
            thread::sleep(Duration::from_millis(300));
            let _ = stream.write_all(b"refused\n");
        },
        |mut service| {
            service.verifier.timeout = Duration::from_millis(500);
            service.request(Plain, &["-", &document], |_| None::<()>)
        },
    );
    assert_eq!(result, Err(Error::new(Code::Uncertain).after_write()));
}
