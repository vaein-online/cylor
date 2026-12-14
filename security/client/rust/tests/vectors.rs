//! Opt-in checks against cylorRef built from this checkout.
use cylor_client::*;
use std::process::Command;

const REF: &str = "../../lean/crypto/.lake/build/bin/cylorRef";

fn bytes(field: &str) -> Vec<u8> {
    hex::decode(field).unwrap()
}

fn replay(v: &Verifier, op: &str, args: &[&str]) -> Result<String> {
    match (op, args) {
        ("verify", [doc, sig]) => {
            let digits = v.verify(&bytes(doc), &bytes(sig))?;
            Ok(digits
                .iter()
                .map(u32::to_string)
                .collect::<Vec<_>>()
                .join("/"))
        }
        ("inspect", [doc, package]) => {
            let e = v.inspect(Record {
                document: &bytes(doc),
                package: &bytes(package),
            })?;
            Ok(format!(
                "{} {} {} {}",
                e.index,
                hex::encode(e.before),
                hex::encode(e.after),
                e.ordinal
            ))
        }
        ("compare", [doc, package, other, other_package, bridge]) => {
            let bridge = (*bridge != "-").then(|| bytes(bridge));
            v.compare(
                Record {
                    document: &bytes(doc),
                    package: &bytes(package),
                },
                Record {
                    document: &bytes(other),
                    package: &bytes(other_package),
                },
                bridge.as_deref(),
            )?;
            Ok("agree".to_owned())
        }
        _ => panic!("bad vector case for {op}"),
    }
}

#[test]
#[ignore = "make -C security rust-offline builds cylorRef and runs both vectors"]
fn published_vectors_match_python_v1() {
    let python = Command::new("python3")
        .args(["-IB", "tests/vectors.py", REF])
        .output()
        .unwrap();
    assert!(
        python.status.success(),
        "{}",
        String::from_utf8_lossy(&python.stderr)
    );
    let cases = String::from_utf8(python.stdout).unwrap();
    let mut endpoints = 0;
    let mut addresses = Vec::new();
    for (i, line) in cases.lines().enumerate() {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [op, key, context, app, expected, args @ ..] = fields.as_slice() else {
            panic!("incomplete case {i}");
        };
        let v = Verifier::new(REF, &bytes(key), &bytes(context), &bytes(app)).unwrap();
        let result = replay(&v, op, args);
        match (*op, &result) {
            ("verify", Ok(address)) => addresses.push(address.clone()),
            ("inspect", Ok(_)) => endpoints += 1,
            _ => (),
        }
        let actual = result.unwrap_or_else(|err| {
            assert!(!err.may_have_changed);
            err.to_string()
        });
        assert_eq!(actual, *expected, "case {i} ({op})");
    }
    assert_eq!(addresses, ["0/0/0"]);
    assert_eq!(endpoints, 7);
    println!(
        "{} Rust and Python v1 results match, address 0/0/0 and 7 endpoints",
        cases.lines().count()
    );
}

#[test]
#[ignore = "requires cylorRef"]
fn native_verdicts_at_full_input_sizes() {
    // Profile f6 uses 32 blocks at each of 16 levels, maximizing byte lengths.
    let mut key = vec![0; 133 + 32 * 132];
    key[3] = 3;
    key[4] = 0xf6;
    for block in key[133..].chunks_exact_mut(132) {
        block[3] = 4;
    }
    let v = Verifier::new(REF, &key, &[0xff; MAX_CONTEXT_BYTES], &[0; MAX_APP_BYTES]).unwrap();
    let document = vec![0x80; MAX_DOCUMENT_BYTES];
    let package = vec![0; v.layout().package_len()];
    let record = Record {
        document: &document,
        package: &package,
    };
    let bridge = vec![0; MAX_BRIDGE_BYTES];
    assert_eq!(
        v.verify(&document, &package[112..]),
        Err(Error::new(Code::Invalid))
    );
    assert_eq!(v.inspect(record), Err(Error::new(Code::Invalid)));
    assert_eq!(
        v.compare(record, record, Some(&bridge)),
        Err(Error::new(Code::Inconclusive))
    );
}
