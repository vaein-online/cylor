use cylor_client::{Code, Error, Index, Number, wire};

#[test]
fn numbers_are_canonical_and_bounded() {
    let capacity = "39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306816";
    let too_large = "13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096";
    assert_eq!(wire::index("0"), Some(Index::MIN));
    assert_eq!(wire::index(&Index::MAX.to_string()), Some(Index::MAX));
    assert_eq!(wire::index(capacity), None);
    assert_eq!(wire::number(capacity), Some(Number::power_of_two(384)));
    assert_eq!(wire::number("0"), Some(Number::MIN));
    assert_eq!(wire::number(&Number::MAX.to_string()), Some(Number::MAX));
    assert_eq!(wire::number(too_large), None);
    for bad in [
        "",
        "-1",
        "-0",
        "+1",
        "00",
        "02",
        "٠",
        "0x10",
        "1 ",
        "1\n",
        &"1".repeat(156),
    ] {
        assert_eq!(wire::number(bad), None);
        assert_eq!(wire::index(bad), None);
    }
}

#[test]
fn binary_fields_and_exactly_one_line() {
    assert_eq!(wire::bytes(b""), "-");
    assert_eq!(wire::bytes(b"\0\xaf\xff"), "00afff");
    let data = (0..=255).collect::<Vec<u8>>();
    assert_eq!(wire::binary(&wire::bytes(&data), 256), Some(data));
    for bad in ["AF", "Af", " f", "fg", "é", "f", "0000", "-"] {
        assert_eq!(wire::binary(bad, 1), None);
    }
    assert!(wire::binary("", usize::MAX).is_none());
    let words = ["verify", "-", "00afff", "-"];
    let line = wire::line(&words).unwrap();
    assert_eq!(line, b"verify - 00afff -\n");
    assert_eq!(wire::reply(&line).unwrap(), words);
    assert!(wire::line(&[]).is_err());
    assert!(wire::line(&["verb", "b c"]).is_err());
    for bad in ["", " ", "\r", "\n", "a\t", "\0", "é", "\x7f"] {
        assert!(wire::line(&["verb", bad]).is_err());
        assert!(wire::reply(format!("verb {bad}\n").as_bytes()).is_none());
    }
    for raw in [
        b"".as_slice(),
        b"ok",
        b"\n",
        b" ok\n",
        b"ok \n",
        b"a  b\n",
        b"a\nb\n",
        b"ok\r\n",
        b"\xff\n",
    ] {
        assert!(wire::reply(raw).is_none());
    }
}

#[test]
fn every_v1_code_retains_its_spelling_and_independent_effect() {
    use Code::*;
    for (code, name) in [
        (Unavailable, "unavailable"),
        (CheckpointLimit, "checkpoint-limit"),
        (Uncertain, "uncertain"),
        (Halted, "halted"),
        (Stopped, "stopped"),
        (Busy, "busy"),
        (Retired, "retired"),
        (Refused, "refused"),
        (ServiceError, "error"),
        (ArchiveLimit, "archive-limit"),
        (Exhausted, "exhausted"),
        (VerifierFailure, "verifier-failure"),
        (Invalid, "invalid"),
        (Impossible, "impossible"),
        (Inconclusive, "inconclusive"),
        (Incomplete, "incomplete"),
        (Authentic, "authentic"),
        (Gap, "gap"),
        (BadBridge, "bad_bridge"),
        (AdoptionError, "adoption_error"),
        (Old, "old"),
        (Stale, "stale"),
        (Conflict, "conflict"),
    ] {
        let err = Error::new(code);
        assert_eq!(err.code, code);
        assert_eq!(err.to_string(), name);
        assert!(!err.may_have_changed);
        assert_eq!(err.after_write().code, code);
        assert!(err.after_write().may_have_changed);
    }
}
