-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts

namespace ViveProofs.Optimization.WordFacts
open Vive.Core SSA SSA.WordFacts

open Memo (Extends)

/-- Once the query has completed, its answer can be recovered from
any extension of the resulting cache, including after queries for
unrelated definitions. -/
def Replays (action : StateM Cache α) := ∀ s,
  Extends s (action s).2 ∧ ∀ t, Extends (action s).2 t → action t = ((action s).1,t)

theorem Replays.pure_ : Replays (pure x) := fun _ => ⟨.self,fun _ _ => rfl⟩

theorem Replays.next_ (h : Replays action) (rest : ∀ x, Replays (f x)) : Replays (action >>= f) := by
  intro s
  obtain ⟨ab,repeatA⟩ := h s
  obtain ⟨bc,repeatB⟩ := rest (action s).1 (action s).2
  refine ⟨ab.trans bc,fun t cd => ?_⟩
  change f (action t).1 (action t).2 = _
  rw [repeatA t (bc.trans cd)]
  exact repeatB t cd

private theorem recorded (v : SSA.Value) (nlit : ∀ n, v ≠ .literal n) (ninput : ∀ i, v ≠ .input i) :
    (known c v s).2[v]? = some (known c v s).1 := by
  unfold known
  rw [Memo.query.eq_3 _ _ _ nlit ninput]
  split
  · assumption
  · simp

private theorem cached (hit : s[v]? = some f) (nlit : ∀ n, v ≠ .literal n) (ninput : ∀ i, v ≠ .input i) :
    known c v s = (f,s) := by
  unfold known
  rw [Memo.query.eq_3 _ _ _ nlit ninput]
  split
  · rename_i eq; rw [hit] at eq; cases eq; rfl
  · rename_i eq; rw [hit] at eq; cases eq

theorem known_replays (c : Context) (v : SSA.Value) : Replays (known c v) := by
  intro s
  refine ⟨(Memo.query c v s).property,fun t h => ?_⟩
  by_cases lit : ∃ n, v = .literal n
  · obtain ⟨n,rfl⟩ := lit
    simp [known,Memo.query]
  by_cases input : ∃ i, v = .input i
  · obtain ⟨i,rfl⟩ := input
    simp [known,Memo.query]
  simp only [not_exists] at lit input
  exact cached (h _ _ (recorded v lit input)) lit input

theorem wordFacts_replays (c : Context) (w : Word) : Replays (wordFacts c w) := by
  cases w <;> first | exact known_replays _ _ | exact .pure_

theorem factsAt_replays (c : Context) (pc : Nat) (w : Word) : Replays (factsAt c pc w) :=
  (wordFacts_replays c w).next_ (fun _ => .pure_)

theorem slotAt_replays (c : Context) (pc home : Nat) : Replays (slotAt c pc home) := by
  unfold slotAt
  split <;> first | exact .pure_ | exact factsAt_replays _ _ _

theorem comparisonAt_replays (c : Context) (pc : Nat) (cmp : Cmp) (a b : Word) :
    Replays (comparisonAt c pc cmp a b) := by
  unfold comparisonAt
  dsimp only
  repeat' first
    | exact Replays.pure_
    | apply (factsAt_replays _ _ _).next_; intro _
    | apply (wordFacts_replays _ _).next_; intro _
    | simp only [pure_bind]
    | split

end ViveProofs.Optimization.WordFacts
