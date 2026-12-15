import Lake
open Lake DSL

/-!
Bazel builds the complete runtime and test suite. Lake builds the Lean library
and the native UTF-8 tests, and provides the editor project model.
-/

package «ws-lean» where
  leanOptions := #[⟨`experimental.module, true⟩]

require «http2-lean» from git
  "https://github.com/pb64-lean/http2-lean.git" @
  "40ece1a9ab9e2ec38e7f459b2d7e68788f6231d0"

require «tls13-lean» from git
  "https://github.com/pb64-lean/tls13-lean.git" @
  "54dc3e80ea8b26ccafc7cfdb2f4f293f95299c55"

target wsUtf8Native pkg : System.FilePath := do
  let nativeDir := pkg.dir / "native"
  let objects ← #["byte_array_utf8.c", "utf8.cc"].mapM fun (name : String) => do
    let file := nativeDir / name
    let src ← inputTextFile file
    let header ← inputTextFile (file.withExtension "h")
    let inputs := src.zipWith (fun source _ => source) header
    buildLeanO ((pkg.irDir / "native" / name).withExtension "o")
      inputs (traceArgs := #["-fPIC", "-O2"])
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "ws_utf8") objects

@[default_target]
lean_lib «Ws» where
  roots := #[`Ws, `Ws.Internal.ByteArrayUtf8]
  moreLinkObjs := #[wsUtf8Native]

@[default_target]
lean_exe utf8_bool_test where
  root := `Test.Utf8BoolTest

@[default_target]
lean_exe utf8_partial_test where
  root := `Test.Utf8PartialTest
