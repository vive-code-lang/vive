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

theorem known_replays (c : Context) (v : SSA.Value) : Replays (known c v) := by
  intro s
  obtain ⟨extends_,issued⟩ := (Memo.query c v s).property
  refine ⟨extends_,fun t h => ?_⟩
  have hit : Memo.ready? c v t = some (known c v s).1 := by
    cases v <;> first | exact issued | exact h _ _ issued
  unfold known
  rw [Memo.query]
  split
  · rename_i k found
    cases Option.some.inj (found.symm.trans hit)
    rfl
  · rename_i wrong; rw [hit] at wrong; cases wrong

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
