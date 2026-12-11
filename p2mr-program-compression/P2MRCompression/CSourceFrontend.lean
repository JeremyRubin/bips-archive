import Lean

namespace P2MRCompression.CSource

private def declarations (name file : String) : IO (List String) := do
  let here := System.FilePath.mk file
  let here ← if ← here.pathExists then pure here
    else Lean.findLean (← Lean.getSrcSearchPath) `P2MRCompression.CSourceFrontend
  let source := here.parent.get! / ".." / "native" / "lz4.c"
  let clang := (← IO.getEnv "P2MR_CLANG").getD "clang"
  let result ← IO.Process.output {
    cmd := clang
    env := #[("DYLD_LIBRARY_PATH", none), ("DYLD_FALLBACK_LIBRARY_PATH", none)]
    args := #["-std=c11", "-D_FORTIFY_SOURCE=0", "-fsyntax-only",
      "-Xclang", "-ast-print", "-Xclang", "-ast-dump-filter", "-Xclang", name, source.toString] }
  unless result.exitCode == 0 do
    throw <| IO.userError s!"Clang failed to import {name}: {result.stderr}"
  return (("\n" ++ result.stdout).splitOn "\nPrinting ").filterMap fun entry =>
    (entry.dropPrefix? (name ++ ":\n")).map (·.trimAscii.toString)

/-- Quote a complete definition from the native LZ4 translation unit. -/
elab "cLZ4Function!" name:str : term => do
  let defs ← declarations name.getString (← Lean.getFileName)
  let [body] := defs.filter (·.endsWith "}")
    | throwError "expected one definition of {name.getString}"
  return Lean.mkStrLit body

elab "cLZ4EnumValue!" name:str : term => do
  let [decl] ← declarations name.getString (← Lean.getFileName)
    | throwError "expected one definition of {name.getString}"
  let some value := (decl.dropPrefix? (name.getString ++ " = ")).bind (·.toString.toNat?)
    | throwError "expected a decimal enum value for {name.getString}"
  return Lean.mkNatLit value

end P2MRCompression.CSource
