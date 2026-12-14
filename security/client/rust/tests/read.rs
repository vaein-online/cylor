//! The scripted peer serves Python first, then checks the Rust request byte for byte.
use cylor_client::{Number, Service, Verifier, wire};
use std::io::{BufRead, BufReader};
use std::process::{Command, Stdio};
use std::time::Duration;

#[test]
fn reads_match_python_v1() {
    let dir = tempfile::tempdir().unwrap();
    let mut peer = Command::new("python3")
        .args(["-I", "-B", "tests/read.py"])
        .arg(dir.path())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut cases = 0;
    for line in BufReader::new(peer.stdout.take().unwrap()).lines() {
        let line = line.unwrap();
        let mut fields = line.splitn(4, ' ');
        let key = hex::decode(fields.next().unwrap()).unwrap();
        let app = match fields.next().unwrap() {
            "-" => vec![],
            word => hex::decode(word).unwrap(),
        };
        let index = wire::index(fields.next().unwrap()).unwrap();
        let expected = fields.next().unwrap();
        let verifier = Verifier::new("unused", &key, b"", &app)
            .unwrap()
            .with_timeout(Duration::from_secs(5))
            .unwrap();
        let token: [u8; 32] = std::array::from_fn(|n| n as u8);
        let service = Service::new(
            verifier,
            dir.path(),
            Number::MAX,
            wire::number("17").unwrap(),
            &token,
        )
        .unwrap();
        let result = match service.read(index) {
            Ok(None) => "none".to_owned(),
            Ok(Some(row)) => format!("row {} {}", hex::encode(row.package), hex::encode(row.skip)),
            Err(error) => {
                assert!(!error.may_have_changed);
                error.to_string()
            }
        };
        cases += 1;
        assert!(result == expected, "unexpected outcome for case {cases}");
    }
    assert!(peer.wait().unwrap().success());
    assert!(cases > 0);
}
