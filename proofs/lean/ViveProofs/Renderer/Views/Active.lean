-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Control
import ViveProofs.Renderer.Views.ABI.Signature
import Vive.Core.Reference.Typing.Readiness
import Vive.Core.Reference.Library.Execution

/-! The selected typing identifies all initialized operands and the
    promised outputs. The supported direct instructions have a
    Reference successor on every reached input. -/
namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference Native
variable {q : CheckedProc}

private theorem object_view (h : ViewC.object t = some (.bytes edit)) : t.octetCarrier.isByteView := by
  unfold ViewC.object at h
  split at h <;> try {simp at h}
  · dsimp only at h; split at h <;> simp at h
  · unfold ViewC.kind? at h
    repeat' split at h
    all_goals simp_all [Ty.isByteView]

theorem descriptors {w : C.Views.Worker} (entry : ViewC.types q.decl.args w.params)
    (locals : ViewC.types (q.decl.locals.take w.locals.length) w.locals)
    (here : Typed.Active p root notes policy q start pc s) : Descriptors w.vars s := by
  intro place i xs ref src
  have tagged := (Option.filter_eq_some.mp ref).2
  cases key : w.vars[i]? <;> simp [key] at tagged
  rename_i v
  cases mode : v.mode.kind <;> simp [mode] at tagged
  rename_i edit
  have all : ViewC.types (q.decl.args ++ q.decl.locals.take w.locals.length) w.vars := by
    unfold ViewC.types at *
    simp [C.Scalar.Worker.vars,entry,locals]
  have match_ := congrArg (·[i]?) all
  simp only [List.getElem?_map,key,Option.map_some,mode] at match_
  obtain ⟨slot,read,ty⟩ := Option.map_eq_some'.mp match_
  change ViewC.object slot.ty = some v.mode.kind at ty
  rw [mode] at ty
  have pos : q.decl.slots[i]? = some slot := by
    unfold Proc.slots
    by_cases arg : i < q.decl.args.length
    · simpa only [List.getElem?_append_left arg] using read
    · have low := Nat.le_of_not_gt arg
      rw [List.getElem?_append_right low,List.getElem?_take] at read
      split at read <;> try contradiction
      simpa [List.getElem?_append_right low] using read
  have cell : s[i]! = some (.record xs) := by simp [getElem!_def,src]
  have value := (here.physical.slot i).typed _ cell
  have bytes : ((Typing.env p q.decl notes.plan).ty i).octetCarrier.isByteView := by
    simpa [Typing.Env.ty,Typing.Env.slot,Typing.env,pos] using object_view ty
  rw [Typed.octet_layout bytes] at value
  cases value

open Vive.Core.Typing Reference.FrameOccupancy.Composition Reference.Typed

theorem readWordUse (typed : WellTyped p root notes) (here : Typed.Active p root notes policy q init pc s)
    (site : q.code[pc]? = some (.step op y n))
    (use_ : (role,src) ∈ (Typing.operands op).1) (consumed : Typed.consumes role) (ty : q.decl.slots[src]?.any (fun s => ViewC.wideInteger s.ty)) :
    ∃ x, readArg s (.reg src) = .ok x := by
  have req := (Typed.local_operands typed here.position.reached site).2
  have refs := Typed.sources req (role,src) use_ consumed
  cases loc : q.decl.slots[src]? <;> simp only [loc,Option.any_none,Option.any_some,Bool.false_eq_true] at ty
  have wide : ViewC.wideInteger ((Typing.env p q.decl notes.plan).ty src) := by
    simpa [Typing.Env.ty,Typing.Env.slot,Typing.env,loc] using ty
  apply (here.physical.retire op).forget.facts (args := #[]) |>.word
  simp [WordOperand,refs,ABI.wideLayout wide,Typed.data_fits]

private theorem ready (good : atom op) (sig : Signature g) (types : HasOperands g op) (reads : Vive.Core.Typing.Reads g f op) :
    Ready g.records (row g f) op := by
  apply Typed.ready _ sig types reads
  all_goals cases op <;> first | contradiction | rfl | exact fun impossible => False.elim (Bool.false_ne_true impossible)

private theorem preserve (good : atom op) : Preserves g op := by
  intro f s policy m out st types reads ran
  cases pass : out.ok
  · exact st.refused ran pass
  cases op <;> try contradiction
  case scalar => simpa only [pass] using st.scalar types reads ran
  case object => exact st.objects types.1 ran pass reads (by simp [Fresh,Operation.lend?]) rfl
  case borrow => exact (st.view_step types reads ran rfl).success pass
  all_goals exact st.simple types.1 reads ran pass rfl

variable {s : Reference.Slots} {m : Reference.Memory} {policy : RunPolicy}

theorem activeStep (good : atom op) (typed : WellTyped p root notes) (control : Dispatch p root notes)
    (here : Active p root notes policy q start pc s) (site : q.code[pc]? = some (.step op y n)) :
    ∃ out, runOp policy s m op = .ok out ∧ Active p root notes policy q start (if out.ok then y else n) out.slots := by
  have claim := here.position.reached
  have sig := (typed.atProc _ (Vive.Core.Typing.reachable_typed typed claim).1).1.1
  obtain ⟨types,reads⟩ := local_operands typed claim site
  have st := here.physical.retire op
  obtain ⟨out,ran⟩ := (st.forget.facts (args := #[])).runs (policy := policy) (mem := m) (ready good sig types reads)
  exact ⟨out,ran,here.op typed control site ran (preserve good st types reads ran)⟩

end ViveProofs.Renderer.Views
