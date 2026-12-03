-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Bounds

/-! Decide a symbolic comparison from an earlier branch or from proven
    operand intervals. An inconclusive query carries no proof. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core.IR

def implies (r s : WordRelation) : Bool :=
  r == s || match r, s with
  | .equal, .atMost | .equal, .atLeast => true
  | .less, .atMost | .less, .different => true
  | .greater, .atLeast | .greater, .different => true
  | _, _ => false

private theorem implication {r s : WordRelation} (h : implies r s) (p : r.holds x y) : s.holds x y := by
  cases r <;> cases s <;> simp_all [implies, WordRelation.holds] <;> omega

def Test.implies (a b : Test) := Lexical.implies a.relation b.relation && a.left == b.left && a.right == b.right

private theorem Test.implication {a b : Test} (h : a.implies b) (p : a.holds v) : b.holds v := by
  simp only [Test.implies,Bool.and_eq_true,beq_iff_eq] at h
  unfold Test.holds at *
  rw [h.1.2,h.2] at p
  exact Lexical.implication h.1.1 p

def separated (r : WordRelation) (a b c d : Nat) : Bool :=
  match r with
  | .equal => a == b && c == d && a == c
  | .different => b < c || d < a
  | .less => b < c | .greater => d < a
  | .atMost => b ≤ c | .atLeast => d ≤ a

private theorem bounds {r : WordRelation} (h : separated r a b c d)
    (x_ : a ≤ x ∧ x ≤ b) (y_ : c ≤ y ∧ y ≤ d) : r.holds x y := by
  cases r <;> simp_all [separated,WordRelation.holds] <;> omega

def Fact (facts : Facts) (p : Inputs → Prop) := ∀ v, facts.holds v → p v
abbrev Decision (facts : Facts) (p : Inputs → Prop) := {b : Bool // Fact facts (fun v => p v ↔ b = true)}

namespace Facts

private def directly (facts : Facts) (t : Test) : Option (PLift (facts.entails t)) := do
  if same : t.left = t.right ∧ implies .equal t.relation then
    return ⟨fun v _ => by
      unfold Test.holds
      rw [same.1]
      exact implication same.2 rfl⟩
  if some_ : ∃ k ∈ facts.about t.left t.right, k.implies t || k.flip.implies t then
    return ⟨by
      intro v known
      obtain ⟨k,h,ok⟩ := some_
      cases Bool.or_eq_true_iff.mp ok with
      | inl a => exact Test.implication a (known k (facts.relevant t.left t.right h))
      | inr b => exact Test.implication b (Test.holds_flip (known k (facts.relevant t.left t.right h)))⟩
  none

def decide? (facts : Facts) (t : Test) : Option (Decision facts t.holds) := do
  if let some yes := directly facts t then
    return ⟨true,fun v h => by simp [yes.down v h]⟩
  if let some no := directly facts t.other then
    return ⟨false,fun v h => by simp [(t.holds_other).mp (no.down v h)]⟩
  let l := Limits.infer facts t.left
  let r := Limits.infer facts t.right
  if yes : separated t.relation l.lo l.hi r.lo r.hi then
    return ⟨true,fun _ h => iff_of_true (bounds yes (l.valid h) (r.valid h)) rfl⟩
  if no : separated (opposite t.relation) l.lo l.hi r.lo r.hi then
    return ⟨false,fun _ h => iff_of_false ((t.holds_other).mp (bounds no (l.valid h) (r.valid h))) Bool.false_ne_true⟩
  none

def prove (facts : Facts) (t : Test) : Option (PLift (facts.entails t)) := do
  let ⟨true,yes⟩ ← decide? facts t | none
  return ⟨fun v h => (yes v h).mpr rfl⟩

private def excludes (facts : Facts) (t : Test) : Option (PLift (facts.entails t.other)) := do
  let l := Limits.infer facts t.left
  let r := Limits.infer facts t.right
  if no : separated (opposite t.relation) l.lo l.hi r.lo r.hi then
    return ⟨fun _ h => bounds no (l.valid h) (r.valid h)⟩
  if bad : l.hi < l.lo ∨ r.hi < r.lo then
    return ⟨fun _ h => by have := l.valid h; have := r.valid h; omega⟩
  directly facts t.other

private def checkEach (facts : Facts) (tests : List Test) (seen : tests ⊆ facts.rules) :
    Option (PLift (Fact facts fun _ => False)) :=
  match tests with
  | [] => none
  | t::ts =>
    match excludes facts t with
    | some h => some ⟨fun v hv => (t.holds_other.mp (h.down v hv)) (hv _ (seen (List.mem_cons_self ..)))⟩
    | none => checkEach facts ts (fun _ h => seen (List.mem_cons_of_mem _ h))

/-- Two source bindings may denote the same captured packet. Independent
    choices of conflicting tags then describe an unreachable state. -/
def impossible? (facts : Facts) := checkEach facts facts.rules (by simp)

end Facts

end Vive.Compiler.Correspondence.Lexical
