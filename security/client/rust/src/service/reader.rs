use super::Operation;
use crate::{
    Bridge, Checkpoint, Index, Number, Reader, ReaderMode, ReceiveOptions, Received, Record,
    Result, Service, wire,
};

impl Service {
    fn reader_fields(&self, reader: &Reader) -> [String; 4] {
        let mode = match reader.mode {
            ReaderMode::Compact => "compact",
            ReaderMode::Archive => "archive",
        };
        [
            reader.number.to_string(),
            hex::encode(reader.token.0),
            wire::bytes(&self.verifier.app),
            mode.to_owned(),
        ]
    }

    /// Inspect the endpoint locally before sending a single receive request.
    /// A conflict can store evidence without moving the head. Reconcile a
    /// possible write by checkpoint before deciding whether to send again.
    pub fn receive(
        &self,
        reader: &Reader,
        record: Record<'_>,
        bridge: Bridge<'_>,
        options: ReceiveOptions,
    ) -> Result<Received> {
        let encoded = wire::bridge(bridge)?;
        let endpoint = self.verifier.inspect(record)?;
        let [number, token, app, mode] = self.reader_fields(reader);
        let flags = match (options.adopt, options.require_full) {
            (false, false) => "-",
            (false, true) => "f",
            (true, false) => "a",
            (true, true) => "af",
        };
        self.request(
            Operation::Receive,
            &[
                &number,
                &token,
                &app,
                &mode,
                &wire::bytes(record.document),
                &wire::bytes(record.package),
                &encoded,
                flags,
            ],
            |reply| match (reply, options.adopt, options.require_full, bridge) {
                (["linked"], false, _, None | Some([])) => Some(Received::Linked),
                (["adopted"], true, false, None) if !endpoint.index.is_zero() => {
                    Some(Received::Adopted)
                }
                (["bridged"], false, false, Some(entries)) => {
                    let size = self.verifier.layout.skip_len();
                    let n = Index::try_from(entries.len() / size).ok()?;
                    (!entries.is_empty()
                        && entries.len().is_multiple_of(size)
                        && n <= endpoint.index)
                        .then_some(Received::Bridged)
                }
                _ => None,
            },
        )
    }

    /// Return the entire validated checkpoint or an error. The configured
    /// byte budget includes the final LF. Check conflicts apart from coverage.
    pub fn checkpoint(&self, reader: &Reader) -> Result<Checkpoint> {
        let [number, token, app, mode] = self.reader_fields(reader);
        self.request(
            Operation::Checkpoint,
            &[&number, &token, &app, &mode],
            |reply| checkpoint(reply, self.verifier.layout.capacity(), reader.mode),
        )
    }
}

fn checkpoint(reply: &[&str], capacity: Number, mode: ReaderMode) -> Option<Checkpoint> {
    let [
        "checkpoint",
        revision,
        count,
        commitment,
        next,
        prefix,
        adoption,
        ranges,
        kept,
        conflicts,
    ] = reply
    else {
        return None;
    };
    let count = wire::number(count)?;
    let next_ordinal = wire::number(next)?;
    if count > next_ordinal || next_ordinal > capacity || count.is_zero() != next_ordinal.is_zero()
    {
        return None;
    }

    // The adopted index and every exclusive gap end are signed records.
    // Each subsequent gap must start strictly after that record.
    let mut accepted = count;
    let mut verified_prefix = count;
    let mut previous = None;
    let adopted = if *adoption == "-" {
        None
    } else {
        let index = wire::number(adoption)?;
        if index.is_zero() || index >= count {
            return None;
        }
        accepted = count.checked_sub(index)?;
        verified_prefix = Number::MIN;
        previous = Some(index);
        Some(Index::try_from(&index).ok()?)
    };
    let mut gaps = Vec::new();
    if *ranges != "-" {
        for pair in ranges.split(',') {
            let (start, end) = pair.split_once(':')?;
            let start = wire::number(start)?;
            let end = wire::number(end)?;
            if previous.is_some_and(|p| start <= p) || start >= end || end >= count {
                return None;
            }
            verified_prefix = verified_prefix.min(start);
            accepted = accepted.checked_sub(end - start)?;
            gaps.push(Index::try_from(&start).ok()?..Index::try_from(&end).ok()?);
            previous = Some(end);
        }
    }

    let retained = match mode {
        ReaderMode::Compact => accepted.min(Number::try_from(1u8).ok()?),
        ReaderMode::Archive => accepted,
    };
    let conflicts = wire::number(conflicts)?;
    let version = accepted.checked_add(conflicts)?;
    if wire::number(prefix)? != verified_prefix
        || wire::number(kept)? != retained
        || wire::number(revision)? != version
    {
        return None;
    }
    Some(Checkpoint {
        version,
        count,
        commitment: wire::binary(commitment, 64)?.try_into().ok()?,
        next_ordinal,
        verified_prefix,
        adopted,
        gaps,
        retained,
        conflicts,
    })
}
