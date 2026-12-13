-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Allocation.Windows

/-! The declarative opcode equations hold under an allocation that
    only redirects reads to other slots of the same declared type. -/
namespace Vive.Core.Typing.Allocation

theorem view {g : Env} (m : ReadMap.Preserves g.slots f) (i) : g.ty (f i) = g.ty i := by
  simpa only [Slot.typeAt?,Option.getD_map,Env.ty,Env.slot] using
    congrArg (fun t : Option Ty => t.getD (default : Slot).ty) (m i)

private theorem projection {g : Env} (m : ReadMap.Preserves g.slots f) (i p) : g.project (f i) p = g.project i p := by
  have eq := m i
  simp only [Slot.typeAt?] at eq
  cases a : g.slots[f i]? <;> cases b : g.slots[i]? <;> simp [a,b,Env.project] at *
  rw [eq]

private theorem literal (r : ReadMap) (x : Arg) : r.argument x = .lit n ↔ x = .lit n := by
  cases x <;> simp [ReadMap.argument]

variable {r : ReadMap} {g : Env}

private theorem source_domain (m : r.Typed g.slots) (a b : Arg) :
    intSource g dst fn (r.argument a) (r.argument b) = intSource g dst fn a b := by
  cases a <;> cases b <;> simp [intSource,ReadMap.argument,view m.words]

private theorem integer (m : r.Typed g.slots) (a : Arg) : g.intArg t src assign (r.argument a) ↔ g.intArg t src assign a := by
  cases a <;> simp [ReadMap.argument,Env.intArg,view m.words,m.words.width]

private theorem floating (m : r.Typed g.slots) (a : Arg) :
    g.floatInteger rep (r.argument a) ↔ g.floatInteger rep a := by
  cases a <;> simp [ReadMap.argument,Env.floatInteger,Env.intArg,view m.words,m.words.width]

private theorem right (m : r.Typed g.slots) (b : Arg) :
    g.rightArg fn t src (r.argument b) ↔ g.rightArg fn t src b := by
  unfold Env.rightArg
  split
  · cases b <;> simp [ReadMap.argument,Env.countArg,view m.words,m.words.width]
  exact integer m b

private theorem cleared (r : ReadMap) : r.operand .clear = id := rfl
private theorem address (r : ReadMap) : r.operand .address = id := rfl
private theorem written (r : ReadMap) : r.operand .write = id := rfl
private theorem taken (r : ReadMap) : r.operand .take = id := rfl

set_option maxHeartbeats 500000 in
theorem shape (m : r.Typed g.slots) (h : Shape g op) : Shape g (r.operation op) := by
  cases op <;> try exact h
  case call => exact call r h
  case openScalar d fn args =>
    let f := r.operand .read
    have regs (xs : List (OpenArg Nat)) : OpenArg.reads (xs.map (OpenArg.map f)) = (OpenArg.reads xs).map f := by
      induction xs with
      | nil => rfl
      | cons a as ih =>
        cases a <;> simp_all [OpenArg.reads,OpenArg.reg?,OpenArg.map,OpenArg.traverse,Id.run]
    have tys : (OpenArg.map g.ty) ∘ OpenArg.map f = OpenArg.map g.ty := by
      funext a
      cases a <;> simp [OpenArg.map,OpenArg.traverse,Id.run,f,ReadMap.operand,view m.places]
    have mapped : r.operation (.openScalar d fn args) = .openScalar d fn (args.map (OpenArg.map f)) := by
      simp [ReadMap.operation,Operation.mapOperands,Operation.traverse,Id.run,List.mapM_id,OpenArg.map,f,written]
    rw [mapped]
    cases fn <;> simp only [Shape,← List.map_take,← List.map_drop,regs,List.length_map,
      List.any_map,List.forall_mem_map,List.map_map,tys,Function.comp_def] at h ⊢
    all_goals cases ids : OpenArg.reads args <;> simpa [ids,f,ReadMap.operand,view m.places] using h
  case' destination op | object op | host op | protocol op | bank op => cases op <;> try exact h
  case' returnOctets _ _ edit => cases edit
  case' object.restore _ _ _ _ edit => cases edit
  case' caseOf _ _ _ borrowed => cases borrowed
  case' scalar d e => cases e <;> try exact h
  all_goals
    simpa only [ReadMap.operation,ReadMap.operand,Operation.mapOperands,Operation.traverse,ScalarOp.traverse,
      pure_bind,Id.run,Shape,Scalar,Destination,Object,Host,Protocol,Bank,view m.places,projection m.places,
      source_domain m,integer m,floating m,right m,literal,List.mapM_id,List.map_id,Bool.false_eq_true,if_true,if_false,cleared,written,taken,address] using h

end Vive.Core.Typing.Allocation
