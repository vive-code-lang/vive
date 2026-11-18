-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration
import Vive.Surface.Declarations
import Vive.Surface.Ownership.Check

open Vive.Surface

private def ordinary := "module raw_outcome; domain N=0..1; domain P=2..9; record Pair { left:P; right:P; } probe(n:N)->Result[P,P] { return Ok(2); } f(n:N)->N { picked:Result[Pair,P] := match probe(n) { Ok(x) => Ok(Pair(x,9)); Err(y) => Err(y); }; return 0; }"
private def resource := "module raw_outcome; domain N=0..1; domain P=2..9; record Pair { left:P; right:P; } resource R; probe(n:N)->Result[P,P] { return Ok(2); } f(n:N)->N { picked:Result[Pair,P] := match probe(n) { Ok(x) => Ok(Pair(x,9)); Err(y) => Err(y); }; return 0; }"

private def rejects (label needle : String) (value : Except String α) : IO Bool := do
  match value with
  | .ok _ => IO.eprintln (label ++ ": unexpectedly admitted"); return false
  | .error why =>
    unless (why.splitOn needle).length > 1 do
      IO.eprintln (label ++ ": " ++ why)
      return false
    return true

def main : IO UInt32 := do
  let .ok plain := parseModule "ordinary.vive" ordinary
    | do
      IO.eprintln "ordinary outcome control did not parse"
      return 1
  let .ok _ := Elaboration.checkProgram #[("ordinary.vive",plain)] {}
    | do
      IO.eprintln "ordinary outcome control did not typecheck"
      return 1
  let .ok parsed := parseModule "resource.vive" resource
    | do
      IO.eprintln "resource outcome fixture did not parse"
      return 1
  unless <- rejects "raw ownership" "checked ownership metadata" (Ownership.analyze "resource.vive" parsed) do return 1
  let owners : TypeEnv := {ownerTypes := ({} : Std.HashMap String String).insert "Unrelated" "Physical"}
  unless <- rejects "owner-only mappings" "S_UNSUPPORTED" (Elaboration.checkProgram #[("ordinary.vive",plain)] owners) do return 1
  let carriers : TypeEnv := {privateCarriers := ({} : Std.HashMap String String).insert "Unrelated" "Physical"}
  unless <- rejects "private carriers" "S_UNSUPPORTED" (Elaboration.checkProgram #[("ordinary.vive",plain)] carriers) do return 1
  IO.println "ordinary control checks; raw outcome ownership and mapping-only contexts reject"
  return 0
