-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.LoanLiveness
import Vive.Core.Check.Refusals

/-! Lifetime insertion reroutes step edges and appends release steps.
    Every original terminal return stays at its original position. -/
namespace Vive.Core.Check.LoanLiveness

structure Exits (before after : Array Instr) : Prop where
  empty : after.isEmpty = before.isEmpty
  returns : ∀ (pc : Nat) (ok : Bool), after[pc]? = some (.ret ok) ↔ before[pc]? = some (.ret ok)

private theorem Exits.refl (code : Array Instr) : Exits code code := ⟨rfl,fun _ _ => Iff.rfl⟩

private theorem Exits.push (h : Exits code ops) (nonempty : code.isEmpty = false) :
    Exits code (ops.push (.step op yes no)) := by
  refine ⟨by simp [nonempty],?_⟩
  intro i ok
  rw [←h.returns,Array.getElem?_push]
  split <;> simp_all

private theorem Exits.update (h : Exits code ops) (original : code[pc]? = some (.step op yes no)) :
    Exits code (ops.set! pc (.step op a b)) := by
  refine ⟨?_,?_⟩
  · rw [←h.empty]; simp [Array.isEmpty]
  intro i ok
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
  by_cases same : pc = i
  · subst i
    simp only [original,↓reduceIte]
    split <;> simp
  simpa [same] using h.returns i ok

private theorem fold {f : α → β → α} {p : α → Prop} {xs : List β} (init : p a)
    (next : ∀ a b, p a → p (f a b)) : p (xs.foldl f a) := by
  induction xs generalizing a with
  | nil => exact init
  | cons b xs ih => exact ih (next _ b init)

private theorem edge (p : Plan) (nonempty : code.isEmpty = false) (h : Exits code ops) :
    Exits code (p.edge d pc dst e ops lines).2.1 := by
  unfold Plan.edge
  dsimp only
  split
  · exact h
  split
  · exact h.push nonempty
  apply fold (p := fun (t : Nat × Array Instr × Array Line) => Exits code t.2.1)
  · exact h.push nonempty
  rintro ⟨k,body,ls⟩ i hold
  dsimp only
  split
  · exact hold
  · exact hold.push nonempty

private theorem inserted (p : Plan) (at_ : code[pc]? = some ins) (h : Exits code ops) :
    Exits code (p.insert d pc ins ops lines).1 := by
  cases ins with
  | jump | fault | ret => exact h
  | step op yes no =>
    have nonempty : code.isEmpty = false := Array.isEmpty_eq_false_iff.mpr (by intro empty; simp [empty] at at_)
    let u := p.info[pc]!
    let a := p.edge d pc yes u.yes ops lines
    let b := if p.canRefuse op then p.edge d pc no u.no a.2.1 a.2.2
      else if yes != no && p.first.contains pc then (no,a.2) else a
    have first : Exits code a.2.1 := edge p nonempty h
    have second : Exits code b.2.1 := by
      unfold b
      split
      · exact edge p nonempty first
      split <;> exact first
    exact second.update at_

theorem Plan.exits (p : Plan) (d code) : Exits code (p.apply d code).2 := by
  simp only [Plan.apply,Std.Range.forIn'_eq_forIn'_range',List.forIn'_pure_yield_eq_foldl,
    Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,Id.run,pure_bind]
  apply fold (p := fun (s : MProd (Array Line) (Array Instr)) => Exits code s.2)
  · exact Exits.refl code
  rintro ⟨ls,ops⟩ ⟨pc,hi⟩ h
  exact inserted p (getElem?_pos code pc (by simpa using hi)) h

theorem exits (callees quiet d code) : Exits code (elaborate callees quiet d code).2 := by
  unfold elaborate
  split
  · exact Exits.refl _
  · exact Plan.exits _ _ _

private def refusal (ins : Instr) := ins matches .ret false

private theorem refused (code : Array Instr) : code.any refusal ↔ ∃ i : Nat, code[i]? = some (.ret false) := by
  have eq (ins : Instr) : refusal ins ↔ ins = .ret false := by
    cases ins <;> simp [refusal]
    rename_i ok
    cases ok <;> simp
  simp only [Array.any_eq_true,eq,Array.getElem?_eq_some_iff]

theorem Plan.fixed_exit (p : Plan) (d code) :
    let (d',code') := p.apply d code
    d'.fixedExit code' = d.fixedExit code := by
  let result := (p.apply d code).2
  have kept := p.exits d code
  have same : result.any refusal = code.any refusal := by
    apply Bool.eq_iff_iff.mpr
    rw [refused,refused]
    exact exists_congr fun pc => kept.returns pc false
  change d.fixedExit result = d.fixedExit code
  unfold Proc.fixedExit Proc.withoutRefusal
  split
  · rfl
  · change (_ && (!result.isEmpty && !result.any refusal)) = (_ && (!code.isEmpty && !code.any refusal))
    rw [kept.empty,same]

/-- The interprocedural refusal guarantee can be computed before or
    after inserting releases at the outgoing edges. -/
theorem fixed_exit (callees quiet d code) :
    let (d',code') := elaborate callees quiet d code
    d'.fixedExit code' = d.fixedExit code := by
  change (elaborate callees quiet d code).1.fixedExit (elaborate callees quiet d code).2 = _
  unfold elaborate
  split
  · rfl
  · exact Plan.fixed_exit _ _ _

end Vive.Core.Check.LoanLiveness
