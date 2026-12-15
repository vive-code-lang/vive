-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Control
import Vive.Core.Reference.Typing.Readiness
import Vive.Core.Reference.Library.Execution

/-! The selected typing identifies all initialized operands and the
    promised outputs. The supported direct instructions have a
    Reference successor on every reached input. -/
namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference Native
variable {q : CheckedProc}

open Vive.Core.Typing Reference.FrameOccupancy.Composition Reference.Typed

theorem readWordUse (typed : WellTyped p root notes) (here : Typed.Active p root notes policy q init pc s)
    (site : q.code[pc]? = some (.step op y n))
    (use_ : (role,src) ∈ (Typing.operands op).1) (consumed : Typed.consumes role) (ty : (q.decl.slots[src]?).map (·.ty) = some .word) :
    ∃ x, readArg s (.reg src) = .ok x := by
  have req := (Typed.local_operands typed here.position.reached site).2
  have refs := Typed.sources req (role,src) use_ consumed
  obtain ⟨v,loc,form⟩ := Option.map_eq_some.mp ty
  have hty : (Typing.env p q.decl notes.plan).ty src = .word := by
    simp [Typing.Env.ty,Typing.Env.slot,Typing.env,loc,form]
  apply (here.physical.retire op).forget.facts (args := #[]) |>.word
  rw [hty] at refs
  unfold WordOperand
  simp [refs,layout,Typed.data_fits]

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
