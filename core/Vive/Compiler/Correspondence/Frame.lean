-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Expression
import Vive.Compiler.Correspondence.Frame.Contract
import Vive.Core.Typing
import Vive.Core.Reference.FrameOccupancy.Composition.Contract

/-! Project checked return occupancy onto the declared Surface ports. -/
namespace Vive.Compiler.Correspondence
open Core Reference
open Reference.FrameOccupancy

namespace Frame

theorem Contract.returned {i : Nat} {f : Port} (cert : Contract s q)
    (actual : Composition.Returned q.decl args ok slots)
    (field : cert.authored[i]? = some f) :
    slots[i]?.join.isSome = f.live ok ∧
    (∀ t, f.ty = .ref t → f.entry = true → f.roots = none → f.live ok = true → slots[i]?.join = args[i]?.join) ∧
    (∀ t j, f.ty = .ref t → f.exact = some j → f.live ok = true → Composition.Anchored q.decl args j →
      ∃ parent child, args[j]?.join = some parent ∧ slots[i]?.join = some (.reference child) ∧
        Composition.Projection parent (.reference child)) := by
  rw [cert.same,List.getElem?_map] at field
  simp only [Option.map_eq_some'] at field
  obtain ⟨slot,get,rfl⟩ := field
  have live : (Port.ofSlot q.decl slot).live ok = q.decl.liveOnExit ok slot := by cases ok <;> rfl
  rw [live]
  refine ⟨actual.present i slot get,?_,?_⟩
  · intro t ty owned noRoot held
    exact actual.preserved i slot t get ty noRoot owned held
  · intro t j ty root held
    change (slot.exactRoot?.bind _) = some j at root
    cases borrow : slot.exactRoot? <;> simp [borrow] at root
    rename_i n
    exact actual.origin i slot t n j get ty borrow (by cases h : Check.slotIndex q.decl n <;> simp_all [Except.toOption]) held

/-- Even when a host effect has no Reference semantics, an abstract
    return in the typed graph satisfies the author's declared exit. -/
theorem Contract.checkedExit (cert : Contract s q) (typed : Typing.WellTyped p root notes)
    (path : Typing.Reached p root notes q pc) (fetch : q.code[pc]? = some (.ret ok))
    (field : cert.authored[i]? = some f) :
    ∃ state : Typing.Point, notes.point q.decl.name pc = some state ∧
      Typing.Returns (Typing.env p q.decl notes.plan) state.frame ok ∧
      Typing.Holds state.frame i (f.live ok) ∧
      ∃ slot : Slot, q.decl.args[i]? = some slot ∧ slot.ty = f.ty ∧ slot.origins = f.roots := by
  obtain ⟨state,atPC,done⟩ := Typing.checked_return (Typing.check_iff.mpr typed) path fetch
  rw [cert.same,List.getElem?_map] at field
  simp only [Option.map_eq_some'] at field
  obtain ⟨slot,get,rfl⟩ := field
  have inside := (List.getElem?_eq_some_iff.mp get).1
  have atSlot : q.decl.slots[i]? = some slot := by
    simpa only [Proc.slots,List.getElem?_append_left inside] using get
  have holds := done (slot,i) (by
    apply List.mem_zipIdx_iff_getElem?.mpr
    simpa [Typing.env] using atSlot)
  simp only [Typing.env,inside,↓reduceIte] at holds
  refine ⟨state,atPC,done,?_,slot,get,rfl,rfl⟩
  cases ok <;> exact holds.1

end Frame

theorem Expression.Certificate.returned {i : Nat} {f : Link.Place} (cert : Certificate c q)
    (actual : Composition.Returned q.decl args ok slots)
    (header : Expression.formals c = .ok fields) (field : fields[i]? = some f) :
    slots[i]?.join.isSome = (if ok then f.success else f.refusal) := by
  rw [cert.frame] at header
  cases header
  have inside := (List.getElem?_eq_some_iff.mp field).1
  have bound : i < q.decl.args.length := Nat.lt_of_lt_of_le inside (by simp [Nat.min_le_left])
  rw [List.getElem?_take_of_lt bound, Link.places_slots, List.getElem?_map] at field
  simp only [Proc.slots,List.getElem?_append_left bound,Option.map_eq_some'] at field
  obtain ⟨slot,get,rfl⟩ := field
  have h := actual.present i slot get
  cases ok <;> simpa using h

end Vive.Compiler.Correspondence
