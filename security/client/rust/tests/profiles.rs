//! Cross-check the public Rust API with the repository's independent model
//! and Python v1 client. The generated keys and signatures are layout fixtures.
use cylor_client::{Code, Index, Layout, Number, Verifier, wire};
use std::process::Command;

#[test]
fn all_profiles_match_python() {
    let python = Command::new("python3")
        .args([
            "-I",
            "-B",
            "-c",
            r#"
import sys
sys.path[:0] = ["..", "../../model"]
import cylor
import cylor_v1

for p in range(256):
    depth, width, height, _, blocks = cylor.decode_profile(p)
    key = cylor.U32(3) + bytes([p]) + bytes(128)
    key += (cylor.U32(cylor.XMSS_OID[height]) + bytes(128)) * blocks
    layout = cylor_v1.Verifier(executable="unused", key=key, context=b"", app=b"")._layout
    assert cylor.sizes(p)[:2] == (len(key), layout.signature)
    print(p, key.hex(), depth, width, layout.signature, layout.package,
          layout.skip, layout.capacity, layout.stride)
"#,
        ])
        .output()
        .unwrap();
    assert!(
        python.status.success(),
        "{}",
        String::from_utf8_lossy(&python.stderr)
    );
    let output = String::from_utf8(python.stdout).unwrap();
    let mut rows = output.lines();
    for profile in 0..=u8::MAX {
        let row = rows.next().unwrap().split_whitespace().collect::<Vec<_>>();
        assert_eq!(row[0], profile.to_string());
        let mut key = hex::decode(row[1]).unwrap();
        let layout = Layout::from_key(&key).unwrap();
        assert_eq!(layout.profile(), profile);
        assert_eq!(layout.depth().to_string(), row[2]);
        assert_eq!(layout.width().to_string(), row[3]);
        assert_eq!(layout.signature_len().to_string(), row[4]);
        assert_eq!(layout.package_len().to_string(), row[5]);
        assert_eq!(layout.skip_len().to_string(), row[6]);
        assert_eq!(layout.capacity().to_string(), row[7]);
        let stride = row[8].parse::<usize>().unwrap();

        // Every OID must be checked, including the last in a multi-key block.
        for offset in (133..key.len()).step_by(132) {
            key[offset] ^= 1;
            assert!(Layout::from_key(&key).is_err());
            key[offset] ^= 1;
        }

        let mut package = vec![0; layout.package_len()];
        package[112] = profile;
        assert_eq!(layout.ordinal(&package), Some(Index::MIN));
        let last = layout.width() - 1;
        for level in package[113..].chunks_mut(stride) {
            level[..4].copy_from_slice(&last.to_be_bytes());
        }
        assert_eq!(
            layout.address(&package[112..]).unwrap(),
            vec![last; layout.depth()]
        );
        let last_ordinal = layout.ordinal(&package).unwrap();
        assert_eq!(
            Number::try_from(&last_ordinal).unwrap() + Number::try_from(1u8).unwrap(),
            layout.capacity()
        );
        if profile == 255 {
            assert_eq!(last_ordinal, Index::MAX);
            assert_eq!(layout.capacity(), Number::power_of_two(384));
        }
        let end = 113 + stride * (layout.depth() - 1);
        package[end..end + 4].copy_from_slice(&layout.width().to_be_bytes());
        assert_eq!(layout.ordinal(&package), None);
    }
    assert!(rows.next().is_none());
}

#[test]
fn wrong_version_profile_lengths_and_digit_order() {
    let mut key = vec![0; 265];
    key[3] = 3;
    key[4] = 0x11;
    key[136] = 4;
    let layout = Layout::from_key(&key).unwrap();
    assert_eq!(layout.signature_len(), 18_517);
    let mut sig = vec![0; 18_517];
    sig[0] = 0x11;
    sig[4] = 1;
    sig[1 + 9160 + 196 + 3] = 2;
    assert_eq!(layout.address(&sig).unwrap(), [1, 2]);
    let package = [&[0; 112][..], sig.as_slice()].concat();
    assert_eq!(layout.ordinal(&package), wire::index("1026"));
    assert_eq!(layout.ordinal(&package[1..]), None);
    assert_eq!(layout.ordinal(&[]), None);
    assert_eq!(layout.address(&sig[..sig.len() - 1]), None);
    sig[0] = 0x10;
    assert!(layout.address(&sig).is_none());
    sig.push(0);
    sig[0] = 0x11;
    assert!(layout.address(&sig).is_none());

    for len in [0, 1, 4, 5, 132, 133, 264, 266] {
        let mut bad = key.clone();
        bad.resize(len, 0);
        let err = Verifier::new("unused", &bad, &[], &[]).unwrap_err();
        assert_eq!(err.code, Code::InvalidArgument);
        assert!(!err.may_have_changed);
    }
    key[3] = 2;
    assert!(Layout::from_key(&key).is_err());
    key[3] = 3;
    key[4] = 0x12;
    assert!(Layout::from_key(&key).is_err());
}
