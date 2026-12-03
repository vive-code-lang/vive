-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Fuel

namespace ViveProofs.HostEntry.Budget
open Vive.Core Reference

/-- Once execution publishes a result it is stable under every
    larger budget. Every smaller budget exhausts instruction fuel. -/
def Exact (run : Nat → Result α) (exhausted : Nat → String) (value : α) (first : Nat) :=
  ∀ n, run n = if first ≤ n then .ok value else .error (exhausted n)

theorem Exact.at (h : Exact run msg v k) : run k = .ok v := by simp [h k]

theorem Exact.unique (a : Exact f err v n) (b : Exact f err' v' k) : n = k ∧ v = v' := by
  have left := (a n).symm.trans (b n)
  have right := (b k).symm.trans (a k)
  simp at left right
  split at left <;> try cases left
  split at right <;> try cases right
  exact ⟨by omega,rfl⟩

theorem Exact.iff (h : Exact run msg v k) : run n = .ok v ↔ k ≤ n := by
  rw [h n]; split <;> simp_all

theorem Exact.transport {f : Nat → Result α} {g : Nat → Result β} (h : Exact f msg a n)
    (ok : ∀ k, f k = .ok a → g k = .ok b)
    (no : ∀ k, f k = .error (msg k) → g k = .error (msg k)) : Exact g msg b n := by
  intro k
  have rk := h k
  split <;> rename_i branch
  · exact ok k (by simpa [branch] using rk)
  · exact no k (by simpa [branch] using rk)

def Stable (f : Nat → Result α) := ∀ {a i j}, f i = .ok a → i ≤ j → f j = .ok a

def Earlier (f : Nat → Result α) (msg : Nat → String) :=
  ∀ {a i j}, f j = .ok a → i ≤ j → f i = .ok a ∨ f i = .error (msg i)

theorem minimum (more : Stable f) (earlier : Earlier f msg) (done : f n = .ok result) :
    ∃ k, Exact f msg result k := by
  induction n with
  | zero => exact ⟨0,fun i => by simpa using more done (Nat.zero_le i)⟩
  | succ n ih =>
    rcases earlier done (Nat.le_succ n) with ok | no
    · exact ih ok
    · refine ⟨n+1,fun i => ?_⟩
      split
      · exact more done (by assumption)
      · rcases earlier done (show i ≤ n+1 by omega) with ok | fail
        · have := more ok (show i ≤ n by omega)
          rw [no] at this; cases this
        · exact fail

end ViveProofs.HostEntry.Budget
