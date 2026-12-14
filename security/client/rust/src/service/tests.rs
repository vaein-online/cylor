use super::Operation::*;
use super::*;
use crate::{Number, Verifier};
use std::io::{BufRead, BufReader, ErrorKind, Read as _, Write};
use std::os::unix::net::{UnixListener, UnixStream};
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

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
            assert_eq!(stream.read(&mut [0]).unwrap(), 0);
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
