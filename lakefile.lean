import Lake
open Lake DSL

/-!
Bazel builds the complete runtime and test suite. Lake builds the Lean library
and the native UTF-8 tests, and provides the editor project model.
-/

package «ws-lean» where
  leanOptions := #[⟨`experimental.module, true⟩]

require «lean-common-utils» from git
  "https://github.com/pb64-lean/lean-common-utils.git" @ "1127e3438dcabe2920224714008a75466d5ea123"

require «http2-lean» from git
  "https://github.com/pb64-lean/http2-lean.git" @
  "5350b5c1be849925dad797f0bd4966588a3839ed"

require «tls13-lean» from git
  "https://github.com/pb64-lean/tls13-lean.git" @
  "025ec49c68e3a6ef5f1745d3e3e52258b44a54c7"

target wsNative pkg : System.FilePath := do
  let nativeDir := pkg.dir / "native"
  let objects ← #["byte_array_utf8.c", "utf8.cc", "pending_task.c"].mapM fun (name : String) => do
    let file := nativeDir / name
    let src ← inputTextFile file
    let header ← inputTextFile (file.withExtension "h")
    let inputs := src.zipWith (fun source _ => source) header
    buildLeanO ((pkg.irDir / "native" / name).withExtension "o")
      inputs (traceArgs := #["-fPIC", "-O2"])
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "ws_native") objects

@[default_target]
lean_lib «Ws» where
  roots := #[`Ws, `Ws.Internal.ByteArrayUtf8]
  moreLinkObjs := #[wsNative]

@[default_target]
lean_exe utf8_bool_test where
  root := `Test.Utf8BoolTest

@[default_target]
lean_exe utf8_partial_test where
  root := `Test.Utf8PartialTest
