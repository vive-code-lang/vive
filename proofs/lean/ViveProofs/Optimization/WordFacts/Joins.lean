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

private theorem merge (list : List (Edge × SSA.Value)) (acc : Option Known)
    {srcs : ∀ e v, (e,v) ∈ list → v ∈ Memo.keys c} :
    Produces c (Covers (fun x => Before acc x ∨ Members c list x)) (Memo.merge c list srcs acc) := by
  induction list generalizing acc with
  | nil =>
    rw [Memo.merge,Produces]
    rintro x (⟨r,rfl,h⟩ | ⟨_,_,mem,_⟩) <;> first | exact h | contradiction
  | cons ev rest recurse =>
    obtain ⟨edge,v⟩ := ev
    rw [Memo.merge,Produces]
    intro f h
    apply (recurse _).lift
    rintro result use x (previous | ⟨e,src,mem,val,guard_⟩)
    · exact use x (.inl (keep previous))
    rcases List.mem_cons.mp mem with first | later
    · cases first
      exact use x (.inl (take (guarded (h x val) guard_)))
    · exact use x (.inr ⟨e,src,later,val,guard_⟩)

theorem compute (c : Context) (v : SSA.Value) : Produces c (Covers (Origin c v)) (Memo.compute c v) := by
  unfold Memo.compute
  split
  · split
    · exact anything
    · rename_i par hit
      apply (merge _ _).lift
      exact fun _ use x issued => use x (.inr (issued.cause par hit))
  · unfold Memo.transfer
    split
    · rename_i op y n hit
      refine operation_sound (value:=Reads (Origin c)) ?_ _ _ ?_
      · intro w mem
        cases w with
        | literal n => exact Supplies.pure_ one
        | use src => exact fun _ _ run => run
        | load _ => exact Supplies.pure_ anything
      · exact fun _ use x issued => use x (issued.cause _ _ _ hit)
    · exact anything
  · exact anything

end ViveProofs.Optimization.WordFacts
