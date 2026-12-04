-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.History.Span

/-! A tracked infinite execution consumes every recorded receipt.
    The index can start above zero when a lexical caller has
    already obtained a finite prefix before entering a supplier. -/
namespace ViveProofs.Expressions.History
open Vive.Core Reference Vive.Compiler.Correspondence
open Progress (Tape count bump Allowed Records)
open Vive.Analysis (Infinite)

def CompleteAt (runs : Journal σ → Prop) (t : Journal σ) (start : Nat) :=
  runs t ∧ ∀ i, start ≤ i → (t i).isSome → ¬runs (cut t i)

theorem CompleteAt.zero : CompleteAt runs t 0 ↔ Minimal runs t := by simp [CompleteAt,Minimal]

theorem CompleteAt.transfer (h : ∀ t, f t ↔ g t) : CompleteAt f t n ↔ CompleteAt g t n := by
  unfold CompleteAt; simp only [h]

def Reached (t : Journal σ) (counts : Nat → Nat) := ∀ i, (t i).isSome → ∃ n, i < counts n

def Tracked (step : α → α → Prop) (index : α → Nat) (t : Journal σ) (start : α) :=
  ∃ f : Nat → α, f 0 = start ∧ (∀ i, step (f i) (f (i+1))) ∧ Reached t (index ∘ f)

theorem Tracked.infinite (h : Tracked next_ index t s) : Infinite next_ s := by
  obtain ⟨f,init,steps,_⟩ := h
  exact ⟨f,init,steps⟩

theorem Tracked.lift (f : α → β) (moves : ∀ a b, left a b → right (f a) (f b)) (same : ∀ a, idx (f a) = index a)
    (h : Tracked left index t x) : Tracked right idx t (f x) := by
  obtain ⟨v,start,step,more⟩ := h
  refine ⟨f ∘ v,congrArg f start,fun i => moves _ _ (step i),?_⟩
  simpa only [Reached,Function.comp_apply,same] using more

private def add (x : α) (f : Nat → α) : Nat → α
  | 0 => x
  | n+1 => f n

theorem Tracked.first (go : step x y) (h : Tracked step index t y) : Tracked step index t x := by
  obtain ⟨f,rfl,moves,last⟩ := h
  refine ⟨add x f,rfl,?_,?_⟩
  · rintro (_|i)
    · exact go
    · exact moves i
  · intro i valid
    obtain ⟨n,lt⟩ := last i valid
    exact ⟨n+1,lt⟩

def Clips (step : Journal σ → α → α → Prop) (idx : α → Nat) :=
  ∀ {t x y}, step t x y → Span t (idx x) (idx y) (fun u => step u x y)

theorem Tracked.from_cut (clipped : Clips step idx) (minimal : CompleteAt (fun u => Infinite (step u) x) t (idx x)) :
    Tracked (step t) idx t x := by
  obtain ⟨⟨f,rfl,moves⟩,exact_⟩ := minimal
  refine ⟨f,rfl,moves,?_⟩
  intro i has
  apply Classical.byContradiction
  intro absent
  have bound : ∀ n, idx (f n) ≤ i := by simpa using absent
  exact exact_ i (bound 0) has ⟨f,rfl,fun k => (clipped (moves k)).through (bound (k+1))⟩

end ViveProofs.Expressions.History
