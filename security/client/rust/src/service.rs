//! One connection and one reply per operation on the supervisor's clients socket.
use crate::{
    Code, Error, Index, MAX_REPLY_BYTES, Record, Result, Row, Service, validate_document, wire,
};
use rustix::event::{PollFd, PollFlags, Timespec, poll};
use rustix::fd::OwnedFd;
use rustix::io::Errno;
use rustix::net::{
    self, AddressFamily, RecvFlags, SendFlags, SocketAddrUnix, SocketFlags, SocketType,
};
use std::path::Path;
use std::time::Instant;

const UNAVAILABLE: Error = Error::new(Code::Unavailable);

// Keep the verb, delivery risk and legal negative replies together.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(test), allow(dead_code, reason = "reader operations are pending"))]
pub(crate) enum Operation {
    Read,
    Plain,
    Publish,
    Receive,
    Checkpoint,
}

impl Operation {
    fn verb(self) -> &'static str {
        match self {
            Self::Read => "read",
            Self::Plain => "plain",
            Self::Publish => "publish",
            Self::Receive => "receive",
            Self::Checkpoint => "checkpoint",
        }
    }

    fn possible_write(self, code: Code) -> Error {
        match self {
            Self::Plain | Self::Publish | Self::Receive => Error::new(code).after_write(),
            Self::Read | Self::Checkpoint => Error::new(code),
        }
    }

    fn rejection(self, reply: &[&str]) -> Option<Error> {
        use Operation::*;
        let code = match (self, reply) {
            (_, ["refused"]) => Code::Refused,
            (_, ["busy"]) => Code::Busy,
            (_, ["stopped"]) => Code::Stopped,
            (_, ["retired"]) => Code::Retired,
            (_, ["halted"]) => return Some(self.possible_write(Code::Halted)),
            (_, ["error", _, ..]) => Code::ServiceError,
            (Plain | Publish, ["exhausted"]) => Code::Exhausted,
            (Checkpoint | Receive, ["archive-limit"]) => Code::ArchiveLimit,
            (Publish, ["conflict"]) => Code::Conflict,
            (Receive, ["conflict"]) => return Some(Error::new(Code::Conflict).after_write()),
            (Receive, ["invalid"]) => Code::Invalid,
            (Receive, ["impossible"]) => Code::Impossible,
            (Receive, ["authentic"]) => Code::Authentic,
            (Receive, ["gap"]) => Code::Gap,
            (Receive, ["bad_bridge"]) => Code::BadBridge,
            (Receive, ["incomplete"]) => Code::Incomplete,
            (Receive, ["adoption_error"]) => Code::AdoptionError,
            (Receive, ["stale"]) => Code::Stale,
            (Receive, ["old"]) => Code::Old,
            _ => return None,
        };
        Some(Error::new(code))
    }
}

fn connect(run_dir: &Path) -> rustix::io::Result<OwnedFd> {
    let address = SocketAddrUnix::new(run_dir.join("clients"))?;
    let fd = net::socket_with(
        AddressFamily::UNIX,
        SocketType::STREAM,
        SocketFlags::NONBLOCK | SocketFlags::CLOEXEC,
        None,
    )?;
    // Linux AF_UNIX connects immediately or fails (including a full queue).
    net::connect(&fd, &address)?;
    Ok(fd)
}

// Poll also wakes for hangups. Let recv drain any final bytes before EOF.
fn ready(fd: &OwnedFd, events: PollFlags, deadline: Instant) -> bool {
    let mut fds = [PollFd::new(fd, events)];
    loop {
        let Some(left) = deadline.checked_duration_since(Instant::now()) else {
            return false;
        };
        let timeout = Timespec::try_from(left).expect("timeout at most one day");
        match poll(&mut fds, Some(&timeout)) {
            Err(Errno::INTR) => continue,
            Ok(1) => return Instant::now() < deadline,
            _ => return false,
        }
    }
}

fn send_request(
    socket: &OwnedFd,
    mut request: &[u8],
    deadline: Instant,
    uncertain: Error,
) -> Result<()> {
    let mut failure = UNAVAILABLE;
    while !request.is_empty() {
        if !ready(socket, PollFlags::OUT, deadline) {
            return Err(failure);
        }
        // Like v1 sendall, even a failed first send may mean delivery.
        failure = uncertain;
        match net::send(socket, request, SendFlags::NOSIGNAL) {
            Ok(0) => return Err(uncertain),
            Ok(n) => request = &request[n..],
            Err(Errno::INTR | Errno::AGAIN) => continue,
            Err(_) => return Err(uncertain),
        }
    }
    Ok(())
}

impl Service {
    fn exchange(&self, op: Operation, request: &[u8]) -> Result<Vec<u8>> {
        let deadline = Instant::now() + self.verifier.timeout;
        let socket = connect(&self.run_dir).map_err(|_| UNAVAILABLE)?;
        let uncertain = op.possible_write(Code::Uncertain);
        send_request(&socket, request, deadline, uncertain)?;

        let (budget, overflow) = if op == Operation::Checkpoint {
            (self.max_checkpoint_bytes, Error::new(Code::CheckpointLimit))
        } else {
            (MAX_REPLY_BYTES, uncertain)
        };
        let mut reply = Vec::new();
        let mut buf = [0; 65536];
        while ready(&socket, PollFlags::IN, deadline) {
            match net::recv(&socket, &mut buf[..], RecvFlags::empty()) {
                Ok((_, 0)) => return Ok(reply),
                Ok((_, n)) if n > budget - reply.len() => return Err(overflow),
                Ok((_, n)) => reply.extend_from_slice(&buf[..n]),
                Err(Errno::INTR | Errno::AGAIN) => continue,
                Err(_) => break,
            }
        }
        Err(uncertain)
    }

    /// Parse only this operation's success replies. Any other shape after
    /// delivery is uncertain unless it is a recognized v1 rejection.
    pub(crate) fn request<T>(
        &self,
        op: Operation,
        args: &[&str],
        parse: impl FnOnce(&[&str]) -> Option<T>,
    ) -> Result<T> {
        let principal = self.principal.to_string();
        let generation = self.generation.to_string();
        let token = hex::encode(self.token.0);
        let mut words = vec![principal.as_str(), &generation, &token, op.verb()];
        words.extend_from_slice(args);
        let raw = self.exchange(op, &wire::line(&words)?)?;
        let uncertain = op.possible_write(Code::Uncertain);
        let reply = wire::reply(&raw).ok_or(uncertain)?;
        if let Some(error) = op.rejection(&reply) {
            return Err(error);
        }
        parse(&reply).ok_or(uncertain)
    }

    /// Spend one position and verify the detached signature under the pinned context.
    /// A lost reply has no lookup. Treat a possible write as a spent position.
    pub fn plain(&self, document: &[u8]) -> Result<Vec<u8>> {
        validate_document(document)?;
        let signature = self.request(
            Operation::Plain,
            &[&wire::bytes(&self.verifier.context), &wire::bytes(document)],
            |reply| match reply {
                ["signature", raw] => wire::binary(raw, self.verifier.layout.signature_len()),
                _ => None,
            },
        )?;
        self.verifier
            .verify(document, &signature)
            .map_err(Error::after_write)?;
        Ok(signature)
    }

    /// Publish at this index and inspect the package under the pinned application.
    /// After a possible write, read and inspect the stored row with the original
    /// document. Repeat only with the same pins, index and exact document.
    pub fn publish(&self, index: Index, document: &[u8]) -> Result<Vec<u8>> {
        validate_document(document)?;
        let package = self.request(
            Operation::Publish,
            &[
                &wire::bytes(&self.verifier.app),
                &index.to_string(),
                &wire::bytes(document),
            ],
            |reply| match reply {
                ["package", raw] => {
                    let bytes = wire::binary(raw, self.verifier.layout.package_len())?;
                    (bytes[..48] == index.to_be_bytes()).then_some(bytes)
                }
                _ => None,
            },
        )?;
        self.verifier
            .inspect(Record {
                document,
                package: &package,
            })
            .map_err(Error::after_write)?;
        Ok(package)
    }

    /// Retrieve a stored package and skip entry, or absence at this index.
    /// Structural checks cannot authenticate a row. Inspect the package
    /// offline with the original document before relying on it.
    pub fn read(&self, index: Index) -> Result<Option<Row>> {
        let layout = self.verifier.layout;
        let app = wire::bytes(&self.verifier.app);
        self.request(
            Operation::Read,
            &[&app, &index.to_string()],
            |reply| match reply {
                ["none"] => Some(None),
                ["row", raw, entry] => {
                    let package = wire::binary(raw, layout.package_len())?;
                    let skip = wire::binary(entry, layout.skip_len())?;
                    if package[..48] != index.to_be_bytes() || index > layout.ordinal(&package)? {
                        return None;
                    }
                    let digits = layout.address(&package[112..])?;
                    let address = &skip[..skip.len() - 64];
                    if !address
                        .chunks_exact(4)
                        .eq(digits.into_iter().map(u32::to_be_bytes))
                    {
                        return None;
                    }
                    Some(Some(Row { package, skip }))
                }
                _ => None,
            },
        )
    }
}

#[cfg(test)]
mod tests;
