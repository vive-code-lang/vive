import Vive.Core.Check
import Vive.Compiler.Load
import Vive.Core.Reference.Host

open Vive.Core

/-- A read-only foreign byte input remains live and unedited across a borrowing call. -/
example (d : Proc) (s : Slot) (ty : s.ty = .bytes) :
    Foreign.checkedParam d s = .ok .readBytes ↔
      d.foreignMode.borrowsBytes ∧ s.live ∧ d.liveOnExit true s ∧
        d.liveOnExit false s ∧ ¬Foreign.editsInput d s := by
  cases b : d.foreignMode.borrowsBytes <;> cases l : s.live <;>
    cases y : d.liveOnExit true s <;> cases n : d.liveOnExit false s <;>
    cases e : Foreign.editsInput d s <;>
    simp [Foreign.checkedParam, Foreign.param, Foreign.methodParam, ty, Ty.isByteView, Ty.byteCarrier, b, l, y, n, e] <;>
    first | rfl | (intro h; contradiction) | skip
  intro h
  generalize ObjectShape.allBitsValid [] Ty.bytes = v at h
  cases v <;> split at h <;> simp at h <;> cases h

private def wordLeaf := "extern c proc read = raw in a:word ok = err =\n"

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
