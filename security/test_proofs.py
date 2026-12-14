"""Exercise the actual Lake target without modifying the checkout or its cache."""

import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory


def build(project, case, error=None):
    result = subprocess.run(
        ["lake", "build"], cwd=project, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True,
    )
    if error is None:
        passed = result.returncode == 0 and "required theorems" in result.stdout
    else:
        # A syntax error, unavailable toolchain or unrelated lint must never count.
        passed = result.returncode != 0 and error in result.stdout
    if not passed:
        raise SystemExit(f"{case} failed (expected {error or 'a successful audit'})\n{result.stdout}")
    print(f"PASS  {'rejected ' if error else ''}{case}", flush=True)


def test_proofs():
    with TemporaryDirectory() as tmp:
        project = shutil.copytree(
            Path(__file__).parent / "lean", Path(tmp) / "lean",
            ignore=shutil.ignore_patterns(".lake"),
        )
        build(project, "clean proof build")
        build(project, "cached proof build")

        # Reuse successful caches. Each fixture replaces the preceding one.
        root = project / "Cylor.lean"
        original = root.read_text()
        for case, source, error in [
            ("placeholder", "theorem unfinished : True := by sorry",
             "declaration uses 'sorry'"),
            ("placeholder with warning demoted",
             "set_option warningAsError false in\ntheorem unfinished : True := by sorry",
             "Unapproved axiom sorryAx in unfinished"),
            ("indirect axiom",
             "axiom extra : True\ntheorem helper : True := extra\ntheorem indirect : True := helper",
             "Unapproved axiom extra in indirect"),
            ("unused axiom", "axiom unused : True", "Unapproved axiom unused in unused"),
            ("foreign binding",
             '@[extern "test_digest"] opaque foreignDigest (input : @& ByteArray) : IO ByteArray',
             "Foreign declaration foreignDigest in proof module Cylor"),
            ("native evaluation", "theorem byNative : 1 = 1 := by native_decide",
             "Unapproved axiom Lean.ofReduceBool in byNative"),
        ]:
            root.write_text(original + "\n" + source + "\n")
            build(project, case, error)

        root.write_text(original)
        build(project, "recovery after rejected proofs")

        # Add a real source file and make the root drop its import.
        module = project / "Cylor" / "Fixture.lean"
        module.write_text("theorem ordinary : True := True.intro\n")
        root.write_text(original + "\nimport Cylor.Fixture\n")
        build(project, "new proof module")
        root.write_text(original)
        build(project, "omitted module", "Proof module Cylor.Fixture is missing")
        module.unlink()

        strong = project / "Cylor" / "Strong.lean"
        strong.write_text(strong.read_text().replace("theorem non_malleable", "def non_malleable"))
        build(project, "missing theorem", "Missing required theorem Cylor.non_malleable")


if __name__ == "__main__":
    test_proofs()
