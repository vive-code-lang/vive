import Vive.Core.Check
import Vive.Compiler.Load
import Vive.Core.Reference.Host

open Vive.Core

/-- Both a parsed declaration and an already constructed procedure use this classifier. -/
example (d : Proc) (s : Slot) (ty : s.ty = .bytes) :
    Foreign.checkedParam d s = .ok .readBytes ↔
      d.foreignMode = .noescape ∧ s.live = true ∧
        d.liveOnExit true s = true ∧ d.liveOnExit false s = true := by
  cases m : d.foreignMode <;> cases l : s.live <;> cases y : d.liveOnExit true s <;>
    cases n : d.liveOnExit false s <;>
    simp [Foreign.checkedParam, Foreign.param, ty, m, l, y, n] <;>
    first | rfl | exact fun impossible => nomatch impossible

private def wordLeaf := "import storage\nprivate foreign trusted nounwind proc read c raw in a:word ok = err =\n"

private def fromFrontend (optIn : Bool) : Result Checked := do
  let p := (← Vive.Frontend.fromFiles {texts := [("client.vive",wordLeaf)]}).program
  let [d] := p.procs | throw "expected exactly one procedure"
  let args := d.args.map fun slot => { slot with ty := .bytes }
  check { p with procs := [{ d with args, foreignMode := if optIn then .noescape else .localCall }] }

def main : IO Unit := do
  match fromFrontend false, fromFrontend true with
  | .error why, .ok _ =>
    unless why.endsWith "foreign byte views require noescape" do throw <| IO.userError why
    IO.println "Core rejects a frontend's unmarked foreign byte input and admits the explicit binding."
  | _, _ => throw <| IO.userError "unexpected foreign declaration admission"
  let input ← Vive.Source.load "bench/foreign/readonly-view/views.vive"
  let p ← IO.ofExcept <| Vive.Compiler.fromFiles input
  match prepareHostEntry p "direct" with
  | .error why =>
    unless why.startsWith "reference execution does not support trusted foreign leaf" do
      throw <| IO.userError why
    IO.println why
  | .ok _ => throw <| IO.userError "Reference executed an unmodeled provider"
