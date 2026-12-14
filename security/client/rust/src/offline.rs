use crate::{Bridge, Code, Endpoint, Error, Record, Result, Verifier, wire};
use rustix::event::{PollFd, PollFlags, Timespec, poll};
use rustix::io::{Errno, ioctl_fionbio, read, write};
use std::os::fd::AsFd;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

const FAILURE: Error = Error::new(Code::VerifierFailure);
// The longest reply is "verified" with two 116-digit indexes and two
// 128-character commitments (501 bytes including separators and LF).
const MAX_OUTPUT: usize = 501;

fn remaining(deadline: Instant) -> Result<Duration> {
    deadline
        .checked_duration_since(Instant::now())
        .ok_or(FAILURE)
}

// Never block in read or write, even for a request much larger than the pipe.
// Retry readiness waits and interrupted system calls against the same deadline.
fn transfer(
    fd: &impl AsFd,
    events: PollFlags,
    deadline: Instant,
    mut operation: impl FnMut() -> rustix::io::Result<usize>,
) -> Result<usize> {
    loop {
        remaining(deadline)?;
        match operation() {
            Err(Errno::INTR) => continue,
            Err(Errno::AGAIN) => {
                let timeout = Timespec::try_from(remaining(deadline)?).map_err(|_| FAILURE)?;
                match poll(&mut [PollFd::new(fd, events)], Some(&timeout)) {
                    Ok(0) => return Err(FAILURE),
                    Ok(_) | Err(Errno::INTR) => continue,
                    Err(_) => return Err(FAILURE),
                }
            }
            result => return result.map_err(|_| FAILURE),
        }
    }
}

fn exchange(child: &mut Child, mut request: &[u8], deadline: Instant) -> Result<Vec<u8>> {
    let input = child.stdin.take().ok_or(FAILURE)?;
    ioctl_fionbio(&input, true).map_err(|_| FAILURE)?;
    while !request.is_empty() {
        let n = transfer(&input, PollFlags::OUT, deadline, || write(&input, request))?;
        if n == 0 {
            return Err(FAILURE);
        }
        request = &request[n..];
    }
    drop(input);

    let output = child.stdout.take().ok_or(FAILURE)?;
    ioctl_fionbio(&output, true).map_err(|_| FAILURE)?;
    let mut reply = vec![0; MAX_OUTPUT + 1];
    let mut used = 0;
    loop {
        let n = transfer(&output, PollFlags::IN, deadline, || {
            read(&output, &mut reply[used..])
        })?;
        if n == 0 {
            break;
        }
        used += n;
        if used > MAX_OUTPUT {
            return Err(FAILURE);
        }
    }
    reply.truncate(used);

    // EOF can precede exit. A blocking wait here would escape the deadline.
    loop {
        let time = remaining(deadline)?;
        if let Some(status) = child.try_wait().map_err(|_| FAILURE)? {
            return status.success().then_some(reply).ok_or(FAILURE);
        }
        std::thread::sleep(time.min(Duration::from_millis(1)));
    }
}

fn commitment(field: &str) -> Result<[u8; 64]> {
    wire::binary(field, 64)
        .and_then(|bytes| bytes.try_into().ok())
        .ok_or(FAILURE)
}

impl Verifier {
    fn offline(&self, words: &[&str]) -> Result<Vec<u8>> {
        let request = wire::line(words)?;
        let deadline = Instant::now() + self.timeout;
        let mut child = Command::new(&self.executable)
            .arg("offline")
            .arg(hex::encode(&self.key))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|_| FAILURE)?;
        let result = exchange(&mut child, &request, deadline);
        if result.is_err() {
            let _ = child.kill();
            let _ = child.wait();
        }
        result
    }

    /// Authenticate a detached signature under the pinned plain context.
    pub fn verify(&self, document: &[u8], signature: &[u8]) -> Result<Vec<u32>> {
        self.validate_signature(document, signature)?;
        let reply = self.offline(&[
            "verify",
            &wire::bytes(&self.context),
            &wire::bytes(document),
            &wire::bytes(signature),
        ])?;
        match wire::reply(&reply).as_deref() {
            Some(["invalid"]) => Err(Error::new(Code::Invalid)),
            Some(["valid", address]) => {
                let digits = self.layout.address(signature).ok_or(FAILURE)?;
                if !digits.iter().map(u32::to_string).eq(address.split('/')) {
                    return Err(FAILURE);
                }
                Ok(digits)
            }
            _ => Err(FAILURE),
        }
    }

    /// Authenticate a revision 2 endpoint under the pinned application.
    pub fn inspect(&self, record: Record<'_>) -> Result<Endpoint> {
        self.validate_record(record)?;
        let reply = self.offline(&[
            "inspect",
            &wire::bytes(&self.app),
            &wire::bytes(record.document),
            &wire::bytes(record.package),
        ])?;
        match wire::reply(&reply).as_deref() {
            Some(["invalid"]) => Err(Error::new(Code::Invalid)),
            Some(["impossible"]) => Err(Error::new(Code::Impossible)),
            Some(["verified", index, before, after, ordinal]) => {
                let index = wire::index(index).ok_or(FAILURE)?;
                let ordinal = wire::index(ordinal).ok_or(FAILURE)?;
                let before = commitment(before)?;
                if index > ordinal
                    || self.layout.ordinal(record.package) != Some(ordinal)
                    || record.package.get(..48) != Some(&index.to_be_bytes())
                    || record.package.get(48..112) != Some(&before)
                {
                    return Err(FAILURE);
                }
                Ok(Endpoint {
                    index,
                    before,
                    after: commitment(after)?,
                    ordinal,
                })
            }
            _ => Err(FAILURE),
        }
    }

    /// Check both endpoints and their consistency. Agreement grants no audit coverage.
    pub fn compare(&self, left: Record<'_>, right: Record<'_>, bridge: Bridge<'_>) -> Result<()> {
        self.validate_record(left)?;
        self.validate_record(right)?;
        let bridge = wire::bridge(bridge)?;
        let reply = self.offline(&[
            "compare",
            &wire::bytes(&self.app),
            &wire::bytes(left.document),
            &wire::bytes(left.package),
            &wire::bytes(right.document),
            &wire::bytes(right.package),
            &bridge,
        ])?;
        match wire::reply(&reply).as_deref() {
            Some(["agree"]) => Ok(()),
            Some(["conflict"]) => Err(Error::new(Code::Conflict)),
            Some(["inconclusive"]) => Err(Error::new(Code::Inconclusive)),
            _ => Err(FAILURE),
        }
    }
}
