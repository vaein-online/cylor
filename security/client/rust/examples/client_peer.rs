//! Test adapter for model/test_client_peer.py. The private input arrives only on stdin.
use cylor_client::{
    Checkpoint, Index, Number, Reader, ReaderMode, ReceiveOptions, Received, Record, Result,
    Service, Verifier, wire,
};
use serde_json::{Value, json};
use std::io;

fn reader(r: &Value) -> Result<Reader> {
    let number = wire::number(&r["number"].to_string()).unwrap();
    let token = hex::decode(r["token"].as_str().unwrap()).unwrap();
    let mode = match r["mode"].as_str().unwrap() {
        "compact" => ReaderMode::Compact,
        "archive" => ReaderMode::Archive,
        _ => panic!("unknown reader mode"),
    };
    Reader::new(number, &token, mode)
}

// The disposable service fixtures use small JSON integers.
fn checkpoint(cp: Checkpoint) -> Value {
    let count = |n: Number| u64::try_from(n).unwrap();
    let index = |n: Index| u64::try_from(n).unwrap();
    let gaps: Vec<_> = cp
        .gaps
        .iter()
        .map(|g| [index(g.start), index(g.end)])
        .collect();
    json!({
        "version": count(cp.version), "count": count(cp.count),
        "commitment": hex::encode(cp.commitment), "next_ordinal": count(cp.next_ordinal),
        "verified_prefix": count(cp.verified_prefix), "adopted": cp.adopted.map(index),
        "gaps": gaps, "retained": count(cp.retained), "conflicts": count(cp.conflicts),
        "complete": cp.complete(),
    })
}

fn call(q: &Value) -> Result<Value> {
    let text = |field: &str| q[field].as_str().unwrap();
    let bytes = |field| hex::decode(text(field)).unwrap();
    let number = |field: &str| wire::number(&q[field].to_string()).unwrap();
    let index = || wire::index(&q["index"].to_string()).unwrap();
    let verifier = Verifier::new(
        text("executable"),
        &bytes("key"),
        &bytes("context"),
        &bytes("app"),
    )?;
    let service = Service::new(
        verifier,
        text("run_dir"),
        number("principal"),
        number("generation"),
        &bytes("token"),
    )?;
    match text("op") {
        "plain" => Ok(json!(hex::encode(service.plain(&bytes("document"))?))),
        "publish" => Ok(json!(hex::encode(
            service.publish(index(), &bytes("document"))?
        ))),
        "read" => {
            let Some(row) = service.read(index())? else {
                return Ok(Value::Null);
            };
            if q.get("document").is_some() {
                service.verifier().inspect(Record {
                    document: &bytes("document"),
                    package: &row.package,
                })?;
            }
            Ok(json!({"package": hex::encode(row.package), "skip": hex::encode(row.skip)}))
        }
        "checkpoint" => Ok(checkpoint(service.checkpoint(&reader(&q["reader"])?)?)),
        "receive" => {
            let reader = reader(&q["reader"])?;
            let record = Record {
                document: &bytes("document"),
                package: &bytes("package"),
            };
            let bridge = (!q["bridge"].is_null()).then(|| bytes("bridge"));
            let options = ReceiveOptions {
                adopt: q["adopt"].as_bool().unwrap(),
                require_full: q["require_full"].as_bool().unwrap(),
            };
            let verdict = service.receive(&reader, record, bridge.as_deref(), options)?;
            Ok(match verdict {
                Received::Linked => json!("linked"),
                Received::Bridged => json!("bridged"),
                Received::Adopted => json!("adopted"),
            })
        }
        _ => panic!("unsupported test call"),
    }
}

fn main() {
    let request = serde_json::from_reader(io::stdin().lock()).unwrap();
    let result = match call(&request) {
        Ok(value) => json!({"ok": value}),
        Err(error) => json!({
            "code": error.code.as_str(),
            "may_have_changed": error.may_have_changed,
        }),
    };
    serde_json::to_writer(io::stdout().lock(), &result).unwrap();
}
