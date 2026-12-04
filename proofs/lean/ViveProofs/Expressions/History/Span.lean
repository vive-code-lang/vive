-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.History.Physical

/-! A completed request consumes a contiguous interval of its tape.
    Every position in the interval carries a receipt. Replacing
    the tape outside this interval preserves the whole derivation. -/
namespace ViveProofs.Expressions.History
open Vive.Core Reference Vive.Compiler.Correspondence
open Progress (Tape count bump Allowed Records)
open Vive.Analysis (Infinite)

def agrees (u t : Journal σ) (lo hi : Nat) := ∀ i, lo ≤ i → i < hi → u i = t i

structure Span (t : Journal σ) (lo hi : Nat) (P : Journal σ → Prop) : Prop where
  ordered : lo ≤ hi
  entries : ∀ i, lo ≤ i → i < hi → (t i).isSome
  lift : ∀ {u}, agrees u t lo hi → P u

namespace Span

theorem quiet (h : ∀ t, P t) : Span t i i P :=
  ⟨Nat.le_refl _,fun _ _ _ => by omega,fun _ => h _⟩

theorem map (h : Span t i j P) (f : ∀ u, P u → Q u) : Span t i j Q :=
  ⟨h.ordered,h.entries,fun e => f _ (h.lift e)⟩

theorem combine (h : Span t i j P) (g : Span t j k Q) (f : ∀ u, P u → Q u → R u) : Span t i k R where
  ordered := Nat.le_trans h.ordered g.ordered
  entries := by
    intro idx lo hi
    by_cases a : idx < j
    · exact h.entries idx lo a
    · exact g.entries idx (Nat.le_of_not_gt a) hi
  lift := fun ok => f _ (h.lift (fun idx lo hi => ok idx lo (Nat.lt_of_lt_of_le hi g.ordered)))
    (g.lift (fun idx lo hi => ok idx (Nat.le_trans h.ordered lo) hi))

theorem through (h : Span t i j P) (ok : j ≤ n) : P (cut t n) :=
  h.lift fun _ _ later => if_pos (Nat.lt_of_lt_of_le later ok)

theorem recover (h : Span (cut t n) i j P) : P t := by
  apply h.lift
  intro x lo hi
  by_cases lt : x < n
  · simp [cut,lt]
  have := h.entries x lo hi
  simp [cut,lt] at this

theorem bound (h : Span (cut t n) i j P) (ok : i ≤ n) : j ≤ n := by
  by_cases lt : n < j
  · have := h.entries n ok lt
    simp [cut] at this
  omega

theorem response (h : replay o t leaf args m a effect b) :
    Span t a.2 b.2 (fun u => replay o u leaf args m a effect b) := by
  obtain ⟨call,used,next_⟩ := h
  refine ⟨by omega,?_,?_⟩
  · intro i lo hi
    have eq : i = a.2 := by omega
    simp [eq,used]
  · exact fun eq => ⟨call,(eq _ (by omega) (by omega)).trans used,next_⟩

theorem step (h : Provider.Step g policy (replay o t) f ks m a exit b) :
    Span t a.2 b.2 (fun u => Provider.Step g policy (replay o u) f ks m a exit b) := by
  cases h with
  | ordinary run => exact quiet (fun _ => .ordinary run)
  | foreign called =>
    cases called with
    | dispatch site prep found leaf supply =>
      exact (response supply).map (fun _ s => .foreign (.dispatch site prep found leaf s))

theorem execution (h : Provider.Execution g policy (replay o t) f ks m a result z b) :
    Span t a.2 b.2 (fun u => Provider.Execution g policy (replay o u) f ks m a result z b) := by
  induction h with
  | stop h => exact (step h).map (fun _ g => .stop g)
  | next h _ ih => exact (step h).combine ih (fun _ g r => .next g r)

end Span

end ViveProofs.Expressions.History
