#![doc = include_str!("../README.md")]
#![forbid(unsafe_code)]

mod error;
mod layout;
mod offline;
mod service;
pub mod wire;

pub use error::{Code, Error, Result};
pub use layout::Layout;

use error::{INVALID, require};
use std::fmt;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::time::Duration;

/// Unsigned 384-bit publication index or signing ordinal.
pub type Index = bnum::Uint<48>;
/// Unsigned 512-bit service identifier or checkpoint quantity.
pub type Number = bnum::Uint<64>;
/// `None` is absent. `Some(&[])` is present and empty.
pub type Bridge<'a> = Option<&'a [u8]>;

pub const MAX_DOCUMENT_BYTES: usize = 1_048_576;
pub const MAX_CONTEXT_BYTES: usize = 4096;
pub const MAX_APP_BYTES: usize = 4096;
pub const MAX_BRIDGE_BYTES: usize = 786_432;
pub const MAX_REPLY_BYTES: usize = 4_194_304;
pub const DEFAULT_TIMEOUT: Duration = Duration::from_secs(120);
pub const MAX_TIMEOUT: Duration = Duration::from_secs(86_400);

pub fn validate_document(document: &[u8]) -> Result<()> {
    require(document.len() <= MAX_DOCUMENT_BYTES)
}

pub fn validate_bridge(bridge: Bridge<'_>) -> Result<()> {
    require(bridge.is_none_or(|data| data.len() <= MAX_BRIDGE_BYTES))
}

fn absolute(path: &Path) -> Result<PathBuf> {
    let raw = path.as_os_str().as_encoded_bytes();
    require(!raw.is_empty() && !raw.contains(&0))?;
    // Pin the location now. The executable or directory may not exist yet.
    let absolute = std::path::absolute(path).map_err(|_| INVALID)?;
    // pathlib drops a trailing slash. Leaving it on an executable path makes
    // Linux require a directory at that location.
    Ok(absolute.components().as_path().to_owned())
}

/// Original bytes paired with a revision 2 package, pending inspection.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Record<'a> {
    pub document: &'a [u8],
    pub package: &'a [u8],
}

/// A stored row has no document. Inspect the package with the original bytes
/// before relying on it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Row {
    pub package: Vec<u8>,
    pub skip: Vec<u8>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Endpoint {
    pub index: Index,
    pub before: [u8; 64],
    pub after: [u8; 64],
    pub ordinal: Index,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReaderMode {
    Compact,
    Archive,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ReceiveOptions {
    pub adopt: bool,
    pub require_full: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Received {
    Linked,
    Bridged,
    Adopted,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Checkpoint {
    pub version: Number,
    pub count: Number,
    pub commitment: [u8; 64],
    pub next_ordinal: Number,
    pub verified_prefix: Number,
    pub adopted: Option<Index>,
    /// Ordered, half-open ranges of unchecked publication indexes.
    pub gaps: Vec<Range<Index>>,
    pub retained: Number,
    pub conflicts: Number,
}

impl Checkpoint {
    /// Coverage only. Check the conflict count separately.
    pub fn complete(&self) -> bool {
        self.verified_prefix == self.count
    }
}

/// Pins for one trusted full v3 public key. No service credentials are needed.
#[derive(Clone, Debug)]
pub struct Verifier {
    executable: PathBuf,
    key: Vec<u8>,
    context: Vec<u8>,
    app: Vec<u8>,
    layout: Layout,
    timeout: Duration,
}

impl Verifier {
    pub fn new(
        executable: impl AsRef<Path>,
        key: &[u8],
        context: &[u8],
        app: &[u8],
    ) -> Result<Self> {
        let layout = Layout::from_key(key)?;
        require(context.len() <= MAX_CONTEXT_BYTES && app.len() <= MAX_APP_BYTES)?;
        Ok(Self {
            executable: absolute(executable.as_ref())?,
            key: key.to_vec(),
            context: context.to_vec(),
            app: app.to_vec(),
            layout,
            timeout: DEFAULT_TIMEOUT,
        })
    }

    /// Each verifier invocation and each socket exchange gets a separate timeout.
    pub fn with_timeout(mut self, timeout: Duration) -> Result<Self> {
        require(!timeout.is_zero() && timeout <= MAX_TIMEOUT)?;
        self.timeout = timeout;
        Ok(self)
    }

    pub fn timeout(&self) -> Duration {
        self.timeout
    }
    pub fn executable(&self) -> &Path {
        &self.executable
    }
    pub fn key(&self) -> &[u8] {
        &self.key
    }
    pub fn context(&self) -> &[u8] {
        &self.context
    }
    pub fn app(&self) -> &[u8] {
        &self.app
    }
    pub fn layout(&self) -> Layout {
        self.layout
    }

    /// Size checks only. Lean gives the verdict on short or malformed signatures.
    pub fn validate_signature(&self, document: &[u8], signature: &[u8]) -> Result<()> {
        validate_document(document)?;
        require(signature.len() <= self.layout.signature_len())
    }

    /// Check a record before inspection, comparison or receipt. Short packages
    /// are eligible for a native verdict, just like short signatures.
    pub fn validate_record(&self, record: Record<'_>) -> Result<()> {
        validate_document(record.document)?;
        require(record.package.len() <= self.layout.package_len())
    }
}

/// Credentials stay private and never enter the public result or error types.
struct Token([u8; 32]);

impl Token {
    fn new(bytes: &[u8]) -> Result<Self> {
        Ok(Self(bytes.try_into().map_err(|_| INVALID)?))
    }
}

impl fmt::Debug for Token {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{} bytes redacted]", self.0.len())
    }
}

/// A provisioned reader on the service.
pub struct Reader {
    number: Number,
    token: Token,
    mode: ReaderMode,
}

impl Reader {
    pub fn new(number: Number, token: &[u8], mode: ReaderMode) -> Result<Self> {
        Ok(Self {
            number,
            token: Token::new(token)?,
            mode,
        })
    }
    pub fn number(&self) -> Number {
        self.number
    }
    pub fn mode(&self) -> ReaderMode {
        self.mode
    }
}

impl fmt::Debug for Reader {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Reader")
            .field("number", &self.number)
            .field("mode", &self.mode)
            .field("token", &self.token)
            .finish()
    }
}

/// A verifier and the supervisor-provided connection details for the same root.
pub struct Service {
    verifier: Verifier,
    run_dir: PathBuf,
    principal: Number,
    generation: Number,
    token: Token,
    max_checkpoint_bytes: usize,
}

impl Service {
    pub fn new(
        verifier: Verifier,
        run_dir: impl AsRef<Path>,
        principal: Number,
        generation: Number,
        token: &[u8],
    ) -> Result<Self> {
        Ok(Self {
            verifier,
            run_dir: absolute(run_dir.as_ref())?,
            principal,
            generation,
            token: Token::new(token)?,
            max_checkpoint_bytes: MAX_REPLY_BYTES,
        })
    }

    /// Override the reply budget for a checkpoint, including the final LF.
    pub fn with_max_checkpoint_bytes(mut self, limit: usize) -> Result<Self> {
        require(limit > 0)?;
        self.max_checkpoint_bytes = limit;
        Ok(self)
    }

    pub fn verifier(&self) -> &Verifier {
        &self.verifier
    }
    pub fn run_dir(&self) -> &Path {
        &self.run_dir
    }
    pub fn principal(&self) -> Number {
        self.principal
    }
    pub fn generation(&self) -> Number {
        self.generation
    }
    pub fn max_checkpoint_bytes(&self) -> usize {
        self.max_checkpoint_bytes
    }
}

impl fmt::Debug for Service {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Service")
            .field("principal", &self.principal)
            .field("generation", &self.generation)
            .field("token", &self.token)
            .finish_non_exhaustive()
    }
}
