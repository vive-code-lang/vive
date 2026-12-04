-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Paths

/-! Ancestry in an ordinary execution with a fixed interpretation of
    resources. Physical preservation and the replies give the
    returned descriptors their declared representation. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing
open FrameOccupancy.Composition (Inputs)

theorem ancestry (typed : WellTyped p root n) (dispatch : Dispatch p root n) (concrete : Instantiated p root n)
    (preserve : Preservation p root n) (valid : Stored.Valid names p root n) :
    Provider.Simulation p policy (Answers p.records names) (Trace names p root n policy) where
  jump h fetch := h.jump typed dispatch fetch
  preflight h fetch no := h.preflight typed dispatch fetch no
  op h fetch ran := h.step typed dispatch concrete fetch ran
    ((physical_simulation typed dispatch concrete preserve).op h.active fetch ran)
  call h fetch prep found ordinary := by
    obtain ⟨child,restore⟩ := h.call typed dispatch concrete valid fetch prep found ordinary (by unfold Literals; intros; trivial)
    exact ⟨child,restore _ (.refl _)⟩
  foreign h fetch prep found native received := by
    obtain ⟨promise,output⟩ := received (h.active.arguments typed concrete fetch prep found)
      (h.arguments typed concrete valid fetch prep found)
    exact h.foreign typed dispatch concrete fetch prep found native promise output

theorem prefix_ancestry (typed : WellTyped p root n) (dispatch : Dispatch p root n) (concrete : Instantiated p root n)
    (preserve : Preservation p root n) (valid : Stored.Valid names p root n)
    (start : Reached p root n q 0) (inputs : Inputs p.records q.decl args) (given : Provider.Supplies p oracle (Answers p.records names))
    (run : Provider.Prefix p policy oracle q args m host f stack mem state)
    (stored : Stored.Bound names q.decl args args := by exact Vive.Core.Reference.Typed.Loans.Stored.Bound.empty) :
    ∃ original, Ancestry p root n policy f.proc original f.pc f.slots names :=
  (ancestry typed dispatch concrete preserve valid).prefix_ given (.entry typed (.enter typed start inputs) (stored.enter (q:=q) inputs.arity)) run

theorem returns_from (typed : WellTyped p root n) (dispatch : Dispatch p root n) (concrete : Instantiated p root n)
    (preserve : Preservation p root n) (valid : Stored.Valid names p root n)
    (start : Reached p root n q 0) (inputs : Inputs p.records q.decl args) (given : Provider.Supplies p oracle (Answers p.records names))
    (run : Provider.Execution p policy oracle (Machine.frame q args) [] m host (.returned ok slots) mem state)
    (stored : Stored.Bound names q.decl args args := by exact Vive.Core.Reference.Typed.Loans.Stored.Bound.empty) :
    Outcome p.records q.decl args ok slots names := by
  obtain ⟨_,h,exit_⟩ := (ancestry typed dispatch concrete preserve valid).returned given (.entry typed (.enter typed start inputs) (stored.enter (q:=q) inputs.arity)) run
  exact h.outcome typed valid inputs.1 exit_

theorem exec_from (typed : WellTyped p root n) (dispatch : Dispatch p root n) (concrete : Instantiated p root n)
    (forms : RecordForms p.records) (tags : WordTags p.records) (pools : NoPoolFinish p root n) (valid : Stored.Valid names p root n)
    (lookup : p.findProc? root = some q) (inputs : Inputs p.records q.decl args)
    (ran : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (.returned ok slots,mem))
    (stored : Stored.Bound names q.decl args args := by exact Vive.Core.Reference.Typed.Loans.Stored.Bound.empty) :
    Outcome p.records q.decl args ok slots names :=
  returns_from typed dispatch concrete (preservation forms tags pools) valid (.enter lookup) inputs
    (Provider.closed_supplies _ _) (Provider.Execution.of_exec (host := ()) ran) stored

end Vive.Core.Reference.Typed.Loans
