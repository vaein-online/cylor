use cylor_client::*;
use std::fmt::Debug;
use std::time::Duration;

fn key() -> Vec<u8> {
    let mut bytes = vec![0; 265];
    bytes[3] = 3;
    bytes[136] = 4;
    bytes
}

fn verifier() -> Verifier {
    Verifier::new("cylorRef", &key(), b"ctx\0", b"\xffapp").unwrap()
}

fn service() -> Service {
    Service::new(verifier(), "run", Number::MAX, Number::MIN, &[12; 32]).unwrap()
}

fn rejected(res: Result<impl Debug>) {
    assert_eq!(res.unwrap_err(), Error::new(Code::InvalidArgument));
}

#[test]
fn pins_are_owned_and_paths_are_absolute_without_opening_them() {
    let mut k = key();
    let v = Verifier::new("./missing/", &k, b"\0\xff", b"a\0b").unwrap();
    k.fill(0);
    assert_eq!(v.key(), key());
    assert_eq!(v.context(), b"\0\xff");
    assert_eq!(v.app(), b"a\0b");
    let cwd = std::env::current_dir().unwrap();
    assert_eq!(v.executable().as_os_str(), cwd.join("missing").as_os_str());
    let s = service();
    assert_eq!(s.run_dir(), cwd.join("run"));
    assert_eq!(s.verifier().key(), key());
    assert_eq!(s.principal(), Number::MAX);
    assert_eq!(s.generation(), Number::MIN);
    for bad in ["", "bad\0path"] {
        rejected(Verifier::new(bad, &key(), &[], &[]));
        rejected(Service::new(
            verifier(),
            bad,
            Number::MIN,
            Number::MAX,
            &[0; 32],
        ));
    }
}

#[test]
fn deadlines_and_budgets() {
    let ns = Duration::from_nanos(1);
    assert_eq!(verifier().timeout(), Duration::from_secs(120));
    rejected(verifier().with_timeout(Duration::ZERO));
    for t in [ns, Duration::from_secs(86_400)] {
        assert_eq!(verifier().with_timeout(t).unwrap().timeout(), t);
    }
    rejected(verifier().with_timeout(Duration::from_secs(86_400) + ns));

    assert_eq!(service().max_checkpoint_bytes(), 4 * 1024 * 1024);
    rejected(service().with_max_checkpoint_bytes(0));
    for n in [
        1,
        MAX_REPLY_BYTES - 1,
        MAX_REPLY_BYTES,
        MAX_REPLY_BYTES + 1,
        usize::MAX,
    ] {
        assert_eq!(
            service()
                .with_max_checkpoint_bytes(n)
                .unwrap()
                .max_checkpoint_bytes(),
            n
        );
    }
}

#[test]
fn limits_preserve_short_inputs_for_lean() {
    let pin = [1; 4097];
    let v = Verifier::new("v", &key(), &pin[..4096], &pin[..4096]).unwrap();
    rejected(Verifier::new("v", &key(), &pin, &[]));
    rejected(Verifier::new("v", &key(), &[], &pin));
    let data = vec![0xff; 1_048_577];
    let doc = &data[..1_048_576];
    let record = |package| Record {
        document: doc,
        package,
    };
    validate_document(&[]).unwrap();
    validate_document(doc).unwrap();
    rejected(validate_document(&data));
    rejected(v.validate_signature(&data, &[]));
    rejected(v.validate_record(Record {
        document: &data,
        package: &[],
    }));
    let length = v.layout().signature_len();
    for n in [0, length - 1, length] {
        v.validate_signature(doc, &data[..n]).unwrap();
    }
    rejected(v.validate_signature(doc, &data[..length + 1]));
    let length = v.layout().package_len();
    for n in [0, length - 1, length] {
        v.validate_record(record(&data[..n])).unwrap();
    }
    rejected(v.validate_record(record(&data[..length + 1])));
    assert_eq!(wire::bridge(None).unwrap(), "-");
    assert_eq!(wire::bridge(Some(b"")).unwrap(), ".");
    assert_eq!(wire::bridge(Some(b"\0\xff")).unwrap(), "00ff");
    assert_eq!(
        wire::bridge(Some(&data[..786_432])).unwrap().len(),
        786_432 * 2
    );
    rejected(wire::bridge(Some(&data[..786_433])));
}

#[test]
fn credentials_are_exact_and_diagnostics_never_include_them() {
    let token = [0xab; 32];
    let owner = |bytes: &[u8]| Service::new(verifier(), "run", Number::MAX, Number::MAX, bytes);
    let reader = |bytes: &[u8]| Reader::new(Number::MAX, bytes, ReaderMode::Archive);
    for bad in [&token[..31], &[0xab; 33][..]] {
        rejected(owner(bad));
        rejected(reader(bad));
    }
    let s = owner(&token).unwrap();
    let r = reader(&token).unwrap();
    assert_eq!(r.mode(), ReaderMode::Archive);
    assert_eq!(r.number(), Number::MAX);
    let err = owner(&token[..31]).unwrap_err();
    let logs = format!("{s:?} {s:#?} {r:?} {r:#?} {err:?} {err:#?} {err}");
    assert!(!logs.contains("abab"));
    assert!(!logs.contains("171"));
    assert_eq!(err.to_string(), "invalid-argument");
}

#[test]
fn complete_checks_coverage_independently_of_conflicts() {
    let capacity = Number::power_of_two(384);
    let mut checkpoint = Checkpoint {
        version: capacity,
        count: capacity,
        commitment: [0; 64],
        next_ordinal: capacity,
        verified_prefix: capacity,
        adopted: None,
        gaps: vec![],
        retained: capacity,
        conflicts: Number::MIN,
    };
    assert!(checkpoint.complete());
    checkpoint.conflicts = Number::try_from(1u8).unwrap();
    checkpoint.version += checkpoint.conflicts;
    assert!(checkpoint.complete());
    checkpoint.verified_prefix = Number::MIN;
    assert!(!checkpoint.complete());
}
