-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Reader

/-! A word count exists exactly when expansion is well-founded
    at the queried type. A cached entry cuts off further expansion.
    The relation describes the field accesses of the actual reader. -/
namespace ViveProofs.Surface.Layout
open Vive.Surface

def Below (e : TypeEnv) (child : Ty) : Ty → Prop
  | .named n => e.layouts[n]? = none ∧
    match e.records[n]? with
    | some fs => ∃ f ∈ fs, f.2 = child
    | none => ∃ vs, e.sums[n]? = some vs ∧ ∃ v ∈ vs, child ∈ v.2
  | .result a b => child = a ∨ child = b
  | _ => False

theorem Measure.finite (m : Measure e t n) : Acc (Below e) t := by
  induction m with
  | known memo => constructor; simp [Below,memo]
  | product memo row _ _ ih =>
    constructor
    intro c edge
    simp only [Below,row] at edge
    obtain ⟨f,mem,rfl⟩ := edge.2
    exact ih f mem
  | variant memo none_ row _ _ ih =>
    constructor
    intro c edge
    simp only [Below,none_,row,Option.some.injEq] at edge
    obtain ⟨_,rfl,v,mem,h⟩ := edge.2
    exact ih v mem _ h
  | result _ _ a b =>
    constructor
    rintro _ (rfl|rfl) <;> assumption
  | scalar memo plain unary => constructor; simp [Below,plain,unary]
  | @atom t h => constructor; cases t <;> simp [Below,Atom] at *

theorem Measure.current (h : Measure e t n) : Measure e t (e.width t) := h.width.symm ▸ h

theorem available (h : Acc (Below e) ty) : Measure e ty (e.width ty) := by
  induction h with
  | intro t _ ih =>
    cases t with
    | named k =>
      cases mem : e.layouts[k]? with
      | some w => exact (Measure.known mem).current
      | none =>
        cases rec_ : e.records[k]? with
        | some fs =>
          apply (Measure.product mem rec_ e.width ?_).current
          intro f see
          exact ih _ ⟨mem,by rw [rec_]; exact ⟨f,see,rfl⟩⟩
        | none =>
          cases alt : e.sums[k]? with
          | some vs =>
            apply (Measure.variant mem rec_ alt e.width ?_).current
            intro v see p get
            exact ih _ ⟨mem,by rw [rec_]; exact ⟨vs,alt,v,see,get⟩⟩
          | none => exact (Measure.scalar mem rec_ alt).current
    | result _ _ => exact (Measure.result (ih _ (.inl rfl)) (ih _ (.inr rfl))).current
    | _ => apply Measure.current (n := 1); exact .atom trivial

theorem finite_iff (e t) : (read? e t).isSome ↔ Acc (Below e) t := by
  constructor
  · intro yes
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp yes
    exact (measured hit).finite
  · intro well
    simp [(available well).read]

end ViveProofs.Surface.Layout
