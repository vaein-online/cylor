//! Test adapter for model/test_client_peer.py. The private input arrives only on stdin.
use cylor_client::{Record, Result, Service, Verifier, wire};
use serde_json::{Value, json};
use std::io;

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
