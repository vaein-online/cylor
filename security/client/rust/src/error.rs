use std::fmt;

/// The caller can distinguish a rejected input from a negative verdict or failed exchange.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Code {
    InvalidArgument,
    Unavailable,
    CheckpointLimit,
    Uncertain,
    Halted,
    Stopped,
    Busy,
    Retired,
    Refused,
    ServiceError,
    ArchiveLimit,
    Exhausted,
    VerifierFailure,
    Invalid,
    Impossible,
    Inconclusive,
    Incomplete,
    Authentic,
    Gap,
    BadBridge,
    AdoptionError,
    Old,
    Stale,
    Conflict,
}

impl Code {
    /// Python v1 spelling. `invalid-argument` corresponds to Python's ValueError.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::InvalidArgument => "invalid-argument",
            Self::Unavailable => "unavailable",
            Self::CheckpointLimit => "checkpoint-limit",
            Self::Uncertain => "uncertain",
            Self::Halted => "halted",
            Self::Stopped => "stopped",
            Self::Busy => "busy",
            Self::Retired => "retired",
            Self::Refused => "refused",
            Self::ServiceError => "error",
            Self::ArchiveLimit => "archive-limit",
            Self::Exhausted => "exhausted",
            Self::VerifierFailure => "verifier-failure",
            Self::Invalid => "invalid",
            Self::Impossible => "impossible",
            Self::Inconclusive => "inconclusive",
            Self::Incomplete => "incomplete",
            Self::Authentic => "authentic",
            Self::Gap => "gap",
            Self::BadBridge => "bad_bridge",
            Self::AdoptionError => "adoption_error",
            Self::Old => "old",
            Self::Stale => "stale",
            Self::Conflict => "conflict",
        }
    }
}

/// Contains no request, reply, token or operating system diagnostic.
///
/// The same code can arise before a receive or after a write. Always inspect
/// `may_have_changed` before deciding whether to reconcile state.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Error {
    pub code: Code,
    /// A signing position, publication or reader state may have changed.
    pub may_have_changed: bool,
}

impl Error {
    pub const fn new(code: Code) -> Self {
        Self {
            code,
            may_have_changed: false,
        }
    }

    /// Preserve the verdict when an earlier operation could have changed state.
    pub const fn after_write(mut self) -> Self {
        self.may_have_changed = true;
        self
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.code.as_str())
    }
}

impl std::error::Error for Error {}

pub type Result<T> = std::result::Result<T, Error>;

pub(crate) const INVALID: Error = Error::new(Code::InvalidArgument);

pub(crate) fn require(valid: bool) -> Result<()> {
    valid.then_some(()).ok_or(INVALID)
}
