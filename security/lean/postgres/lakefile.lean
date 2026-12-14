import Lake
open Lake DSL

-- `run_io` runs while the file is read, so each value is its own constant.
def cryptoLibDir : String := run_io do
  return (← IO.Process.run { cmd := "pkg-config", args := #["--variable=libdir", "libcrypto"] }).trim

def pqLibDir : String := run_io do
  return (← IO.Process.run { cmd := "pkg-config", args := #["--variable=libdir", "libpq"] }).trim

def pqIncludeDir : String := run_io do
  return (← IO.Process.run { cmd := "pkg-config", args := #["--variable=includedir", "libpq"] }).trim

-- As in the crypto package, search the host library directory before Lean's glibc.
package cylorPostgres where
  leanOptions := #[⟨`warningAsError, true⟩]
  moreLinkArgs := #["-L" ++ cryptoLibDir, "-lcrypto", "-L" ++ pqLibDir, "-lpq"]

require cylorCrypto from ".." / "crypto"

extern_lib cylor_pg pkg := do
  let src ← inputTextFile (pkg.dir / "native.c")
  let obj ← buildO (pkg.buildDir / "native.o") src
    #["-I", (← getLeanIncludeDir).toString, "-I", pqIncludeDir]
    #["-std=c11", "-Wall", "-Wextra", "-Werror", "-fPIC"]
  buildStaticLib (pkg.nativeLibDir / nameToStaticLib "cylor_pg") #[obj]

lean_lib Pg

lean_lib CylorPostgres

lean_lib CylorService

lean_lib ServiceIO

@[default_target]
lean_exe cylorService where
  root := `Service

@[default_target]
lean_exe checkService where
  root := `CheckService

@[default_target]
lean_exe checkPostgres where
  root := `CheckPostgres
