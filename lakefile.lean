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
  "c8d79e622a55e3fdcb30cdd6bff5a264872befb5"

require «tls13-lean» from git
  "https://github.com/pb64-lean/tls13-lean.git" @
  "a7077f0071de8abedc724d968f60d0c770a4b227"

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
