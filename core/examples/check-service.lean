import Vive.StandardFrontend

/-! Run `lake env lean examples/check-service.lean` to compare the current
editable pilot with its Lean witness, including every opcode and edge. -/
open Vive

-- Structural comparison of both instruction trees, including scoped view bodies.
deriving instance DecidableEq for Memory.Program, System.Arg, System.Bin, System.Cmp, System.Op,
  LinkProgram.Op, Interface.Settlement.Action, ProtocolLibrary.Op, AtomicLibrary.Op, Language.Instr

private instance : DecidableEq (Language.Instr Standard.Op Standard.Cut) := inferInstance
private instance : DecidableEq Standard.Ctx := inferInstance

private def checked (src : String) := do
  Frontend.compileWith StandardFrontend.dialect (← Frontend.parse src)

private def matchesPilot (src : String) : Bool :=
  match checked src with
  | .error _ => false
  | .ok p =>
    let expected := Standard.source 713
    decide (p.image = expected.map Elaborate.SourceProc.blocks ∧
      p.core.map (fun f => (f.entry,f.exits)) = expected.map (fun f => (f.entry,f.exits))) &&
      (StandardFrontend.checkExecutable p).isOk

#guard matchesPilot (include_str "service.vive")

private def retry := include_str "service-retry.vive"
#guard ! (checked retry).isOk
#guard (checked (retry.replace "submit -> finish_applied abandon_attempt" "reconcile -> finish_applied abandon_attempt")).isOk
