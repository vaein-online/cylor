use verifpal::{Verbosity, set_verbosity, verify_report_with_source_opts};

// One equality and four confidentiality queries hold. The last value is public.
const EXPECTED: &str = "e0c0c0c0c0c1";

fn main() -> Result<(), String> {
    set_verbosity(Verbosity::Silent);
    for name in ["disclosure.vp", "bridge.vp"] {
        for sessions in [1, 2] {
            let case = format!("{name} sessions={sessions}");
            let (result, _) = verify_report_with_source_opts(name, sessions, false);
            let report = result.map_err(|error| format!("{case}: {error}"))?;
            let code = report.code();
            if code != EXPECTED {
                return Err(format!("{case}: expected {EXPECTED}, got {code}"));
            }
            println!("PASS  {case}  {code}");
        }
    }
    Ok(())
}
