-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Memo

/-! Memoizing expansions preserves the complete ordered scan and
    the first refusal of the ordinary traversal. -/
namespace Vive.Analysis.Reachable
open Memo

variable {α κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
  {key : α → κ} {next : α → Except String (List α)} (agree : Agrees key next)

private theorem expansion (f : α) (cache) :
    (expand key next agree f cache).map (·.1.val) = next f := by
  cases h : cache.get? (key f) with
  | some item =>
    simp only [expand,h]
    exact (item.property f rfl).symm
  | none =>
    simp only [expand,h,pure_bind]
    split <;> rename_i _ h <;> exact h.symm

variable [BEq α] [Hashable α] [LawfulBEq α]

private def Returns (pending seen : List α) (result : Except String (List α)) :=
  ∀ (marks : Seen seen) cache, ∃ ret, walk key next agree pending seen marks cache = some ret ∧ ret.val = result

private theorem skip (known : seen.contains f = true) (tail : Returns agree pending seen result) :
    Returns agree (f :: pending) seen result := by
  intro marks cache
  obtain ⟨_,ran,ok⟩ := tail marks cache
  rw [walk.eq_def]
  dsimp only
  rw [dif_pos ((marks.exact _).trans known),ran]
  exact ⟨_,rfl,ok⟩

private theorem visit (fresh : seen.contains f = false) (called : next f = .ok children)
    (tail : Returns agree (children ++ pending) (f :: seen) result) :
    Returns agree (f :: pending) seen result := by
  intro marks cache
  have expanded := (expansion agree f cache).trans called
  cases hit : expand key next agree f cache <;> rw [hit] at expanded
  · contradiction
  rename_i pair
  obtain ⟨item,cache'⟩ := pair
  cases Except.ok.inj expanded
  obtain ⟨_,ran,ok⟩ := tail (marks.add f) cache'
  rw [walk.eq_def]
  dsimp only
  rw [dif_neg (by simp only [marks.exact,fresh]; decide),hit]
  simp only [ran]
  exact ⟨_,rfl,ok⟩

private theorem scan_exec (run : Scan next pending seen fs) : Returns agree pending seen (.ok fs) := by
  induction run with
  | finish => intro marks cache; rw [walk.eq_def]; exact ⟨_,rfl,rfl⟩
  | skip known _ ih => exact skip agree known ih
  | visit fresh called _ ih => exact visit agree fresh called ih

private theorem refusal_exec (fail : Refusal next pending seen tried culprit msg) :
    Returns agree pending seen (.error msg) := by
  induction fail with
  | skip known _ ih => exact skip agree known ih
  | visit fresh called _ ih => exact visit agree fresh called ih
  | @stop f _ _ _ fresh bad =>
    intro marks cache
    have expanded := (expansion agree f cache).trans bad
    cases hit : expand key next agree f cache <;> rw [hit] at expanded
    · cases Except.error.inj expanded
      rw [walk.eq_def]
      dsimp only
      rw [dif_neg (by simp only [marks.exact,fresh]; decide),hit]
      exact ⟨_,rfl,rfl⟩
    contradiction

theorem memoFromRoots_iff (roots : List α) :
    memoFromRoots roots key next agree = .ok fs ↔ Scan next roots [] fs := by
  constructor
  · exact (start key next agree roots).property _
  intro run
  obtain ⟨v,ran,ok⟩ := scan_exec agree run ⟨{},by simp⟩ {}
  simpa [memoFromRoots,start,ran] using ok

theorem memoFromRoots_error (fail : Refusal next roots [] tried culprit msg) :
    memoFromRoots roots key next agree = .error msg := by
  obtain ⟨v,ran,ok⟩ := refusal_exec agree fail ⟨{},by simp⟩ {}
  simpa [memoFromRoots,start,ran] using ok

end Vive.Analysis.Reachable
