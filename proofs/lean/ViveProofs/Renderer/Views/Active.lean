-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Control
import Vive.Core.Reference.Typing.Readiness
import Vive.Core.Reference.Library.Execution

/-! The selected typing identifies all initialized operands and the
    promised outputs. The supported direct instructions have a
    Reference successor on every reached input. -/
namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference Native
open C.Views (Vars Block Worker)
variable {vars : Vars} {b : Block} {q : CheckedProc} {w : Worker}

def atom : Op → Bool
  | .endLoans .. | .borrow .. | .scalar .. | .equalViews .. => true
  | .move .. | .drop .. | .clear .. | .cmp .. | .set .. | .bin .. | .divmod .. | .lookup .. | .select .. | .countZeros .. | .len .. | .byteLoad .. | .byteStore .. => true
  | _ => false

theorem byteAtom (rule : ViewC.byteWith bnd fits vars cond_ t op) : atom op := by
  unfold ViewC.byteWith at rule
  split at rule <;> first | rfl | contradiction

theorem packedAtom (rule : ViewC.packedWith bounds size vars y n t op) : atom op := by
  have h := rule.2.2.2
  unfold ViewC.field at h
  split at h <;> first | rfl | contradiction

theorem atomic (rule : ViewC.operation vars y n op b) : atom op := by
  unfold ViewC.operation at rule
  split at rule <;> try {split at rule <;> first | rfl | contradiction}
  · have rule := rule.2
    unfold ViewC.assignments at rule
    split at rule <;> first | rfl | contradiction
  · exact byteAtom rule.2.2
  · exact packedAtom rule
  · contradiction

private theorem atomAt {pc : Nat} (fit : ViewC.Fits q w) (site : q.code[pc]? = some (.step op y n)) : atom op := by
  obtain ⟨_,_,rule⟩ := fit.site site
  exact atomic rule

private theorem single (im : ViewC.Image p root sym unit) (here : Vive.Core.Typing.Reached p root notes q pc) :
    q = im.proc := by
  induction here with
  | enter found => exact Option.some.inj (found.symm.trans im.found)
  | next _ _ _ ih => exact ih
  | callback _ site _ _ _ _ ih | call _ site _ _ ih =>
    rw [ih] at site
    have := atomAt im.fits site
    contradiction

theorem dispatch (im : ViewC.Image p root sym unit) : Typed.Dispatch p root notes := by
  constructor
  intro q pc nm ts ids ws y n callee reach site
  rw [single im reach.reached] at site
  have := atomAt im.fits site
  contradiction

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
  cases op <;> try contradiction
  case scalar => exact scalar_inputs types reads
  case equalViews => exact .inr (.inl (equal_views types reads))
  all_goals
    have refs := sources reads
    have args := wordArgs types reads rfl
    have shape := types.1
    operand_facts at refs args
    simp only [Vive.Core.Typing.Shape] at shape
    simp only [Ready, WordOperands, ByteOperands, ProductOperands, DenseOperands, SparseOperands, SequenceOperands,
      or_false, false_or, or_true, true_or]
  case borrow d i path =>
    obtain ⟨_,hit,_⟩ := Option.map_eq_some.mp shape
    have field : (row g f)[i]! = .data (layout g.records (g.ty i)) := by
      cases indirect : path.indirect <;> simpa [indirect] using refs
    rw [field,project_layout hit]
    rfl
  case byteStore => rw [refs,mutable_byte_layout shape]; exact ⟨data_fits,args.2,args.1⟩
  case byteLoad => rw [refs, byte_layout shape.2]; exact ⟨data_fits, args⟩
  case len => exact storage_input refs (length_input sig types)
  case lookup => simp [WordOperand,refs,shape,layout,data_fits]
  case divmod => exact ⟨args.2,args.1⟩
  all_goals first
    | exact args
    | simp [args, refs, shape, Fact.present, Fact.kind, layout, StorageOperand, StorageRead.accepts, data_fits]

private theorem preserve (good : atom op) : Preserves g op := by
  intro f s policy m out st types reads ran
  cases pass : out.ok
  · exact st.refused ran pass
  cases op <;> try contradiction
  case scalar => simpa only [pass] using st.scalar types reads ran
  case borrow => exact st.views types reads ran pass rfl
  all_goals exact st.simple types.1 reads ran pass rfl (by unfold Fresh; intros; trivial)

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

theorem progress (fit : ViewC.Fits q w) (typed : WellTyped p root notes) (control : Dispatch p root notes)
    (here : Active p root notes policy q start pc s) :
    ∃ next, Machine.advance p policy ⟨q,pc,s⟩ [] m = .ok next ∧ match next with
      | .stop (.returned ok slots) _ => Parameters p.records q.decl (q.decl.liveOnExit ok) slots
      | .next f .. => Active p root notes policy q start f.pc f.slots
      | .stop (.fault _) _ => False := by
  have claim := here.position.reached
  obtain ⟨_,_,ins,site,_,_,_⟩ := Typed.site typed claim
  cases ins with
  | fault =>
    obtain ⟨b,_,rule⟩ := fit.site site
    cases b <;> contradiction
  | ret ok =>
    refine ⟨.stop (.returned ok s) m,?_,here.outputs typed site⟩
    simp [Machine.advance,site,pure,Except.pure]
  | jump dst =>
    refine ⟨.next ⟨q,dst,s⟩ [] m,?_,here.jump typed control site⟩
    simp [Machine.advance,site,pure,Except.pure]
  | step op y n =>
    obtain ⟨_,ran,next⟩ := activeStep (atomAt fit site) typed control here site
    exact ⟨_,Reference.Library.advance_step site ran,next⟩

end ViveProofs.Renderer.Views
