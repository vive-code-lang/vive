-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Keys.Order

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

/-- Ordinary owner ordering is lexicographic on the live word sequence.
    The empty sequence precedes every nonempty sequence. -/
def precedes : List UInt64 → List UInt64 → Prop
  | [],_ => True
  | _::_,[] => False
  | a::xs,b::ys => a.toNat ≤ b.toNat ∧ (a = b → precedes xs ys)

theorem precedes_refl (xs) : precedes xs xs := by
  induction xs <;> simp_all [precedes]

theorem precedes_trans {xs ys zs} (a : precedes xs ys) (b : precedes ys zs) : precedes xs zs := by
  induction xs generalizing ys zs with
  | nil => exact True.intro
  | cons x xs ih =>
    cases ys with
    | nil => exact a.elim
    | cons y ys =>
      cases zs with
      | nil => exact b.elim
      | cons z zs =>
        refine ⟨Nat.le_trans a.1 b.1,?_⟩
        intro eq
        subst z
        have same : x = y := UInt64.toNat_inj.mp (Nat.le_antisymm a.1 b.1)
        exact ih (a.2 same) (b.2 same.symm)

theorem precedes_antisymm {xs ys} (a : precedes xs ys) (b : precedes ys xs) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [precedes]
  | cons x xs ih =>
    cases ys with
    | nil => exact a.elim
    | cons y ys =>
      have eq : x = y := UInt64.toNat_inj.mp (Nat.le_antisymm a.1 b.1)
      rw [ih (a.2 eq) (b.2 eq.symm),eq]

def lex : Order (List UInt64) := ⟨precedes,precedes_refl,precedes_trans⟩

theorem Rank.cons (h : Rank lex xs ys r) (a : UInt64) : Rank lex (a::xs) (a::ys) r :=
  ⟨h.values,by simpa [lex,precedes] using h.left,by simpa [lex,precedes] using h.right⟩

theorem Rank.head {a b : UInt64} (ne : a ≠ b) :
    Rank lex (a::xs) (b::ys) (Words.rank a b) := by
  refine IndexedSort.Rank.integerKeys a b ?_ ?_
  · simp [lex,precedes,ne,UInt64.le_iff_toNat_le]
  · simp [lex,precedes,Ne.symm ne,UInt64.le_iff_toNat_le]

theorem Rank.lengths (a b : List UInt64) (done : a = [] ∨ b = []) (common : Nat)
    (hf : common + a.length < UInt64.size) (hg : common + b.length < UInt64.size) :
    Rank lex a b (Words.rank (common+a.length).toUInt64 (common+b.length).toUInt64) := by
  have left : (common+a.length).toUInt64.toNat = common+a.length := Nat.mod_eq_of_lt hf
  have right : (common+b.length).toUInt64.toNat = common+b.length := Nat.mod_eq_of_lt hg
  refine IndexedSort.Rank.integerKeys _ _ ?_ ?_ <;> rw [UInt64.le_iff_toNat_le,left,right]
  all_goals cases a <;> cases b <;> simp_all [lex,precedes]

end ViveProofs.Libraries.StructuralKeys
