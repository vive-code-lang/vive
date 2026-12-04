-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Selection

/-! Splitting every hint vector at a common boundary
    preserves selection. Positions in the second
    component use offsets relative to that boundary. -/
namespace ViveProofs.Inference.Bodies.Conversions.Permutation
open Vive.Surface Vive.Surface.Elaboration Unification

abbrev Rel := Hints → Hints → Prop
def merged (p : Rel) (hs : Hints) := ∃ a b, p a b ∧ a ++ b = hs
def first (p : Rel) (a : Hints) := ∃ b, p a b
def second (p : Rel) (b : Hints) := ∃ a, p a b
def hasWidth (p : Rel) (n : Nat) := ∀ a b, p a b → a.length = n

private theorem front (h : hasWidth p n) (lt : i < n) : Open (merged p) i ↔ Open (first p) i := by
  apply not_congr
  apply exists_congr
  intro t
  constructor
  · rintro g a ⟨b,k⟩
    have r := g (a++b) ⟨a,b,k,rfl⟩
    rw [List.getElem?_append_left ((h a b k).symm ▸ lt)] at r
    exact r
  · rintro g _ ⟨a,b,k,rfl⟩
    rw [List.getElem?_append_left ((h a b k).symm ▸ lt)]
    exact g a ⟨b,k⟩

private theorem lookup {a b : Hints} (equal : a.length = n) (i : Nat) :
    (a++b)[n+i]? = b[i]? := by
  rw [List.getElem?_append_right (by omega),equal,Nat.add_sub_cancel_left]

private theorem back (h : hasWidth p n) (i : Nat) : Open (merged p) (n+i) ↔ Open (second p) i := by
  apply not_congr
  apply exists_congr
  intro t
  constructor
  · rintro g b ⟨a,k⟩
    have r := g (a++b) ⟨a,b,k,rfl⟩
    rwa [lookup (h a b k)] at r
  · rintro g _ ⟨a,b,k,rfl⟩
    rw [lookup (h a b k)]
    exact g b ⟨a,k⟩

theorem split_iff (fixed_ : hasWidth p a.length) :
    Selects (merged p) (a++b) ↔ Selects (first p) a ∧ Selects (second p) b := by
  constructor
  · intro h
    constructor
    · intro i ty t hit open_
      have lt := (List.getElem?_eq_some_iff.mp hit).choose
      exact h i ty t (by rw [List.getElem?_append_left lt,hit]) ((front fixed_ lt).mpr open_)
    · intro i ty t hit open_
      exact h (a.length+i) ty t (by rw [lookup rfl,hit]) ((back fixed_ i).mpr open_)
  · rintro ⟨l,r⟩ i ty t hit open_
    by_cases lt : i < a.length
    · rw [List.getElem?_append_left lt] at hit
      exact l i _ _ hit ((front fixed_ lt).mp open_)
    rw [List.getElem?_append_right (by omega)] at hit
    apply r (i-a.length) _ _ hit
    apply (back fixed_ (i-a.length)).mp
    rwa [show a.length + (i - a.length) = i by omega]

end ViveProofs.Inference.Bodies.Conversions.Permutation
