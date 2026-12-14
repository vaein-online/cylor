import Lake
open Lake DSL

-- Ubuntu's libcrypto uses newer glibc symbols than the copy bundled
-- with leanc 4.15. Search the host library directory before Lean's glibc.
def cryptoLibDir : String := run_io do
  let dir ← IO.Process.run { cmd := "pkg-config", args := #["--variable=libdir", "libcrypto"] }
  return dir.trim

package cylorCrypto where
  leanOptions := #[⟨`warningAsError, true⟩]
  moreLinkArgs := #["-L" ++ cryptoLibDir, "-lcrypto"]

require cylor from ".."

extern_lib cylor_digest pkg := do
  let src ← inputTextFile (pkg.dir / "digest.c")
  let obj ← buildO (pkg.buildDir / "digest.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-std=c11", "-Wall", "-Wextra", "-Werror", "-fPIC"]
  buildStaticLib (pkg.nativeLibDir / nameToStaticLib "cylor_digest") #[obj]

extern_lib cylor_local pkg := do
  let src ← inputTextFile (pkg.dir / "local_store.c")
  let obj ← buildO (pkg.buildDir / "local_store.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-std=c11", "-Wall", "-Wextra", "-Werror", "-fPIC"]
  buildStaticLib (pkg.nativeLibDir / nameToStaticLib "cylor_local") #[obj]

lean_lib CylorOpenSSL

lean_lib TestHashes

lean_lib CylorSigner

lean_lib CylorHistory

lean_lib TreeJobs

lean_lib CylorLocal

lean_lib HistoryIO

lean_lib StoreIO

@[default_target]
lean_exe cylorRef where
  root := `Reference

@[default_target]
lean_exe checkCrypto where
  root := `CheckCrypto

@[default_target]
lean_exe checkBridge where
  root := `CheckBridge

@[default_target]
lean_exe checkVerify where
  root := `CheckVerify

@[default_target]
lean_exe checkSigning where
  root := `CheckSigning

@[default_target]
lean_exe checkCompact where
  root := `CheckCompact

@[default_target]
lean_exe checkHistory where
  root := `CheckHistory

@[default_target]
lean_exe checkStore where
  root := `CheckStore

@[default_target]
lean_exe checkActions where
  root := `CheckActions

-- Timings only. Built on request, so `lake build` and CI leave it out.
lean_exe cylorBench where
  root := `Bench

lean_exe benchPauses where
  root := `BenchPauses
