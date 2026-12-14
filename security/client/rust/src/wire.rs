//! Pure v1 field and line codecs shared by the two transports.
//!
//! Decoders return `None` on malformed data. The caller maps that to
//! `VerifierFailure` or `Uncertain` according to the source of the reply.
//! Apply the operation's input and reply limits before encoding or parsing.

use crate::{Bridge, Index, Number, Result, error::require, validate_bridge};

pub fn bytes(data: &[u8]) -> String {
    if data.is_empty() {
        "-".to_owned()
    } else {
        hex::encode(data)
    }
}

pub fn bridge(data: Bridge<'_>) -> Result<String> {
    validate_bridge(data)?;
    Ok(match data {
        None => "-".to_owned(),
        Some([]) => ".".to_owned(),
        Some(entries) => hex::encode(entries),
    })
}

/// A fixed-width lowercase hex field, such as a commitment or signature.
pub fn binary(word: &str, size: usize) -> Option<Vec<u8>> {
    if word.len() != size.checked_mul(2)? || word.bytes().any(|b| b.is_ascii_uppercase()) {
        return None;
    }
    hex::decode(word).ok()
}

fn decimal<T: std::str::FromStr>(word: &str) -> Option<T> {
    if word.len() > 155
        || (word.len() > 1 && word.starts_with('0'))
        || !word.bytes().all(|b| b.is_ascii_digit())
    {
        return None;
    }
    word.parse().ok()
}

pub fn number(word: &str) -> Option<Number> {
    decimal(word)
}
pub fn index(word: &str) -> Option<Index> {
    decimal(word)
}

fn field(word: &str) -> bool {
    !word.is_empty() && word.bytes().all(|b| b.is_ascii_graphic())
}

/// Build a single request. Callers must keep credential-bearing lines private.
pub fn line(words: &[&str]) -> Result<Vec<u8>> {
    require(!words.is_empty() && words.iter().all(|word| field(word)))?;
    let mut line = words.join(" ").into_bytes();
    line.push(b'\n');
    Ok(line)
}

/// Parse the whole reply, including exactly one terminating LF.
pub fn reply(raw: &[u8]) -> Option<Vec<&str>> {
    let line = std::str::from_utf8(raw.strip_suffix(b"\n")?).ok()?;
    line.split(' ')
        .map(|word| field(word).then_some(word))
        .collect()
}
