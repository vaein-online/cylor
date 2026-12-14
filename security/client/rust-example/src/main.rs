//! One fresh disposable root and compact reader. Run with make -C security rust-client.
use cylor_client::{
    Checkpoint, Code, Error, Index, Number, Reader, ReaderMode, ReceiveOptions, Received, Record,
    Service, Verifier, wire,
};
use std::{env, fs, io::Read};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

// Our immutable originals and publication indexes survive both invocations.
const NOTE: &[u8] = &[0; 4];
const DOCUMENTS: [&[u8]; 3] = [b"", b"entry\0one", b"\xfftwo"];

fn lost(error: Error) -> bool {
    error.code == Code::Uncertain && error.may_have_changed
}

fn publish(service: &Service, index: Index, document: &[u8]) -> Result<Vec<u8>> {
    match service.publish(index, document) {
        Ok(package) => Ok(package),
        Err(e) if lost(e) => {
            // Preserve the possible write if either check fails or the row is absent.
            let row = service.read(index).map_err(|_| e)?.ok_or(e)?;
            let endpoint = service
                .verifier()
                .inspect(Record {
                    document,
                    package: &row.package,
                })
                .map_err(|_| e)?;
            if endpoint.index != index {
                return Err(e.into());
            }
            println!("publish uncertain, authenticated stored index {index}");
            Ok(row.package)
        }
        Err(e) => Err(e.into()),
    }
}

fn receive_first(service: &Service, reader: &Reader, first: Record<'_>) -> Result<()> {
    let before = service.checkpoint(reader)?;
    assert!(before.version.is_zero() && before.count.is_zero());
    let full = ReceiveOptions {
        require_full: true,
        adopt: false,
    };
    match service.receive(reader, first, None, full) {
        Ok(Received::Linked) => (),
        Ok(_) => return Err("expected a link from genesis".into()),
        Err(e) if lost(e) => {
            // This reader has a single writer. Check the exact advance before continuing.
            let after = service.checkpoint(reader).map_err(|_| e)?;
            let entry = service.verifier().inspect(first).map_err(|_| e)?;
            let one = Number::try_from(1u8).unwrap();
            let expected = Checkpoint {
                version: before.version + one,
                count: one,
                commitment: entry.after,
                next_ordinal: Number::try_from(&entry.ordinal).unwrap() + one,
                verified_prefix: one,
                retained: one,
                ..before // Adoption, gaps and conflicts must be unchanged.
            };
            if before.commitment != entry.before || after != expected {
                return Err(e.into());
            }
            println!("receive uncertain, checkpoint confirms index 0");
        }
        Err(e) => return Err(e.into()),
    }
    Ok(())
}

fn online(service: &Service, reader: &Reader) -> Result<()> {
    fs::create_dir("saved")?; // Never reuse artifacts from an earlier run.
    match service.plain(NOTE) {
        Ok(signature) => fs::write("saved/signature", signature)?,
        Err(e) if lost(e) => println!("plain uncertain, count as spent and do not retry"),
        Err(e) => return Err(e.into()),
    }

    let mut packages = Vec::new();
    for (k, document) in DOCUMENTS.iter().enumerate() {
        let package = publish(service, Index::try_from(k).unwrap(), document)?;
        fs::write(format!("saved/{k}"), &package)?;
        packages.push(package);
    }
    let record = |k: usize| Record {
        document: DOCUMENTS[k],
        package: &packages[k],
    };
    let middle = service
        .read(Index::try_from(1u8).unwrap())?
        .ok_or("missing index 1")?;
    assert_eq!(middle.package, packages[1]);
    fs::write("saved/skip", &middle.skip)?;

    receive_first(service, reader, record(0))?;
    let verdict = service.receive(
        reader,
        record(2),
        Some(&middle.skip),
        ReceiveOptions::default(),
    )?;
    assert_eq!(verdict, Received::Bridged);
    let cp = service.checkpoint(reader)?;
    println!(
        "reader count {}, verified prefix {}, gaps {:?}, conflicts {}",
        cp.count, cp.verified_prefix, cp.gaps, cp.conflicts
    );
    fs::write("saved/head", cp.commitment)?;
    Ok(())
}

fn offline(verifier: &Verifier) -> Result<()> {
    if fs::exists("saved/signature")? {
        let address = verifier.verify(NOTE, &fs::read("saved/signature")?)?;
        println!("offline address {address:?}");
    } else {
        println!("no detached signature to verify");
    }
    let first = Record {
        document: DOCUMENTS[0],
        package: &fs::read("saved/0")?,
    };
    let last = Record {
        document: DOCUMENTS[2],
        package: &fs::read("saved/2")?,
    };
    let endpoint = verifier.inspect(last)?;
    assert_eq!(endpoint.after.as_slice(), fs::read("saved/head")?);
    verifier.compare(first, last, Some(&fs::read("saved/skip")?))?;
    println!("endpoint {}, comparison agree", endpoint.index);
    Ok(())
}

fn main() -> Result<()> {
    let mut args = env::args().skip(1);
    let executable = args.next().ok_or("expected cylorRef path")?;
    let key = args.next().ok_or("expected trusted public key")?;
    let key = wire::binary(&key, key.len() / 2).ok_or("bad key encoding")?;
    let verifier = Verifier::new(executable, &key, b"example", b"journal\0v2")?;
    let Some(run_dir) = args.next() else {
        return offline(&verifier);
    };

    // The supervisor passes the two 32-byte tokens through a private pipe.
    let mut tokens = [0; 64];
    std::io::stdin().read_exact(&mut tokens)?;
    let mut number = || {
        args.next()
            .and_then(|s| wire::number(&s))
            .ok_or("expected identifier")
    };
    let service = Service::new(verifier, run_dir, number()?, number()?, &tokens[..32])?;
    let reader = Reader::new(number()?, &tokens[32..], ReaderMode::Compact)?;
    online(&service, &reader)
}
