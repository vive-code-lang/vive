-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration
import Vive.Surface.Declarations
import Vive.Surface.Ownership.Check

open Vive.Surface

private def source := "module unchecked; domain N=0..1; resource R; probe(n:N)->Result[N,N] { return Ok(n); } f(n:N)->N { value:N := match probe(n) { Ok(x) => x; Err(y) => y; }; return value; }"
private def ordinary := "module mapping; domain N=0..1; probe(n:N)->Result[N,N] { return Ok(n); } f(n:N)->N { value:N := match probe(n) { Ok(x) => x; Err(y) => y; }; return value; }"

private def rejects (label needle : String) (value : Except String α) : IO Bool := do
  match value with
  | .ok _ => do
    IO.eprintln (label ++ ": unexpectedly admitted")
    return false
  | .error why => do
    unless (why.splitOn needle).length > 1 do
      IO.eprintln (label ++ ": " ++ why)
      return false
    return true

def main : IO UInt32 := do
  let .ok parsed := parseModule "unchecked.vive" source
    | do
      IO.eprintln "raw fixture did not parse"
      return 1
  unless ← rejects "raw ownership" "checked ownership metadata" (Ownership.analyze "unchecked.vive" parsed) do return 1
  let .ok plain := parseModule "mapping.vive" ordinary
    | do
      IO.eprintln "mapping fixture did not parse"
      return 1
  let owners : TypeEnv := {ownerTypes := ({} : Std.HashMap String String).insert "Unrelated" "Physical"}
  unless ← rejects "owner mappings" "S_UNSUPPORTED" (Elaboration.checkProgram #[("mapping.vive",plain)] owners) do return 1
  let carriers : TypeEnv := {privateCarriers := ({} : Std.HashMap String String).insert "Unrelated" "Physical"}
  unless ← rejects "private carriers" "S_UNSUPPORTED" (Elaboration.checkProgram #[("mapping.vive",plain)] carriers) do return 1
  IO.println "raw ownership and mapping-only contexts reject without checked certification"
  return 0
