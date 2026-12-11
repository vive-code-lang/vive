-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ValueInputs.Origin
import Vive.Core.Check.Inputs
import Vive.Core.Result.Lists
import ViveProofs.CoreSyntax.Policy.Binding.Relation
import ViveProofs.Diagnostics.SourceRows.Origin

/-! Staging replaces a leading directive by output moves at
    successful exits. By-value bindings prepend input copies.
    Both transformations preserve every direct source call. -/
namespace ViveProofs.CoreSyntax.Policy.Binding
open Vive.Core
open Diagnostics.SourceRows (loop)
open Result (bind_ok)

private abbrev State := MProd (Array Line) (Array Nat)

theorem branch {test : Prop} [Decidable test] {a b : Result α}
    (ok : (if test then a else b) = .ok v) : test ∧ a = .ok v ∨ ¬test ∧ b = .ok v := by
  split at ok <;> simp_all

theorem staged (ok : StagedResults.expand d = .ok out) : Kept d out := by
  simp only [StagedResults.expand,pure_bind,Std.Range.forIn'_eq_forIn'_range'] at ok
  split at ok <;> try {cases Except.ok.inj ok; exact Kept.refl _}
  rename_i directive first
  rcases branch ok with ⟨test,ok⟩ | ⟨test,ok⟩ <;> try {cases Except.ok.inj ok; exact Kept.refl _}
  rcases branch ok with ⟨_,ok⟩ | ⟨_,ok⟩ <;> try contradiction
  rcases branch ok with ⟨_,ok⟩ | ⟨_,ok⟩ <;> try contradiction
  rcases branch ok with ⟨_,ok⟩ | ⟨_,ok⟩ <;> try contradiction
  obtain ⟨state,run,done⟩ := bind_ok ok
  cases Except.ok.inj done
  refine ⟨rfl,fun row mem plain => ⟨row,?_,rfl⟩⟩
  change row ∈ state.1
  obtain ⟨idx,valid,at_⟩ := Array.mem_iff_getElem.mp mem
  have start : 1 ≤ idx := by
    cases idx with
    | succ _ => omega
    | zero =>
      rw [getElem?_pos d.body 0 valid,at_] at first
      cases Option.some.inj first
      have eq := plain.head
      rw [eq_of_beq test] at eq
      simp at eq
  apply visit' (key:=idx) (fun s : State => row ∈ s.1) run
  · left
    simp [Std.Range.size]
    omega
  · rintro i hi ⟨body,starts⟩
    unfold Result.Ensures
    intro next h
    dsimp only at h
    split at h
    · obtain ⟨written,moves,h⟩ := bind_ok h
      have remains := loop (fun b => row ∈ body → row ∈ b) moves id (by
        rintro result _ acc pre
        rw [Result.ensures_pure]
        exact fun old => Array.mem_push.mpr (.inl (pre old)))
      cases Except.ok.inj h
      rintro (rfl|old)
      · exact Array.mem_push.mpr (.inr at_.symm)
      · exact Array.mem_push.mpr (.inl (remains old))
    · cases Except.ok.inj h
      rintro (rfl|old)
      · exact Array.mem_push.mpr (.inr at_.symm)
      · exact Array.mem_push.mpr (.inl old)

theorem copies (ok : ValueInputs.copyInputs d names = .ok out) : Kept d out := by
  obtain ⟨⟨_,_⟩,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  exact ⟨rfl,fun row mem _ => ⟨row,Array.mem_append.mpr (.inr mem),rfl⟩⟩

theorem generated (ok : ValueInputs.addGenerated d names = .ok out) : Kept d out := by
  have kept := copies ok
  exact ⟨kept.header,kept.calls⟩

theorem values (ok : ValueInputs.expand d = .ok out) : Kept d out := by
  obtain ⟨_,stage,more⟩ := ValueInputs.expansion ok
  have first := staged stage
  rcases more with ⟨_,rfl⟩|⟨_,copy⟩
  · exact first
  · exact first.then_ (copies copy)

theorem expanded (ok : Admission.expandInput false d = .ok out) (applicable : d.byteMap = none) : Kept d out := by
  simp only [Admission.expandInput,Admission.initialFrame,Bool.false_eq_true,if_false,applicable] at ok
  have kept := values (Result.of_mapError ok)
  exact ⟨kept.header,kept.calls⟩

end ViveProofs.CoreSyntax.Policy.Binding
