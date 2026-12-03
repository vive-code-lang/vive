-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Calculation

namespace ViveProofs.Optimization.WordFacts
open Vive.Core SSA SSA.WordFacts

private def Members (c : Context) (list : List (Edge × SSA.Value)) (x : UInt64) :=
  ∃ e v, (e,v) ∈ list ∧ Origin c v x ∧ Guarded c e v x

private def Before (acc : Option Known) (x : UInt64) := ∃ r, acc = some r ∧ Matches r x

private theorem take {acc : Option Known} (concrete : Matches f x) : Before (some (acc.elim f (·.join f))) x := by
  cases acc
  · exact ⟨_,rfl,concrete⟩
  · exact ⟨_,rfl,joined_right concrete⟩

private theorem keep (h : Before acc x) : Before (some (acc.elim f (·.join f))) x := by
  obtain ⟨r,rfl,m⟩ := h
  exact ⟨_,rfl,joined_left m⟩

variable {find : Memo.Lookup c σ} (ok : ∀ v mem, Ensures inv (Covers (Origin c v)) (find v mem))
include ok

private theorem merge (list : List (Edge × SSA.Value)) (acc : Option Known)
    {srcs : ∀ e v, (e,v) ∈ list → v ∈ Memo.keys c} :
    Ensures inv (Covers (fun x => Before acc x ∨ Members c list x)) (Memo.merge find list srcs acc) := by
  induction list generalizing acc with
  | nil =>
    rw [Memo.merge]
    apply Ensures.pure_
    rintro x (⟨r,rfl,h⟩ | ⟨_,_,mem,_⟩) <;> first | exact h | contradiction
  | cons ev rest recurse =>
    obtain ⟨edge,v⟩ := ev
    rw [Memo.merge]
    apply (ok _ _).then_
    intro f h
    apply (recurse _).lift
    rintro result use x (previous | ⟨e,src,mem,val,guard_⟩)
    · exact use x (.inl (keep previous))
    rcases List.mem_cons.mp mem with first | later
    · cases first
      exact use x (.inl (take (guarded (h x val) guard_)))
    · exact use x (.inr ⟨e,src,later,val,guard_⟩)

theorem compute (v : SSA.Value) : Ensures inv (Covers (Origin c v)) (Memo.compute find v) := by
  unfold Memo.compute
  split
  · split
    · exact Ensures.pure_ anything
    · rename_i par hit
      apply (merge ok _ _).lift
      exact fun _ use x issued => use x (.inr (issued.cause par hit))
  · split
    · rename_i op y n hit
      refine Ensures.lift (q := Covers (Calculates (Reads (Origin c)) _ op)) (operation_sound ?_) ?_
      · intro w mem
        cases w <;> first | exact Ensures.pure_ one | exact ok _ _ | exact Ensures.pure_ anything
      · exact fun _ use x issued => use x (issued.cause _ _ _ hit)
    · exact Ensures.pure_ anything
  · exact Ensures.pure_ anything

end ViveProofs.Optimization.WordFacts
