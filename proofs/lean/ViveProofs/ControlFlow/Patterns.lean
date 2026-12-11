-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.MatchCalls
import ViveProofs.ControlFlow.Spans

/-! A matching call emits the call followed by the selected case tests.
    Labels from the input are relocated to the first emitted instruction. -/
namespace ViveProofs.ControlFlow

open Vive.Core Check

private def ValidLabels (d : Proc) := ∀ x ∈ d.labels, x.2 < d.body.size

private theorem variant (located : ValidLabels d)
    (ok : Syntax.Variants.matchValue records d line name words = .ok out) :
    ValidLabels out ∧ d.body.size ≤ out.body.size := by
  simp only [Syntax.Variants.matchValue,pure_bind] at ok
  repeat' first
    | split at ok
    | obtain ⟨_,read,ok⟩ := Result.bind_ok ok
    | contradiction
  all_goals
    cases Except.ok.inj ok
    let P := fun (_ : Nat) (proc : Proc) => ValidLabels proc ∧ d.body.size ≤ proc.body.size
    have main := progress P (i := 0) (val := d) ⟨located,Nat.le_refl _⟩ read (by
      rintro _ ⟨⟨tag,payload,hit⟩,i⟩ s ⟨good,size⟩
      rw [Result.ensures_pure]
      refine ⟨?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | tail
        · simp
        · simpa using Nat.lt_succ_of_lt (good x tail)
      · simp only [Array.size_push]; omega)
    exact main

private theorem appended (ok : Syntax.Variants.matchValue records input site held arms = .ok result)
    (valid : ValidLabels base) (same : input.labels = base.labels) (more : base.body.size < input.body.size) :
    ValidLabels result ∧ base.body.size < result.body.size := by
  have first : ValidLabels input := fun x mem => Nat.lt_trans (valid _ (same ▸ mem)) more
  obtain ⟨labels,expanded⟩ := variant first ok
  exact ⟨labels,Nat.lt_of_lt_of_le more expanded⟩

private abbrev State := MProd Proc (MProd (Std.HashSet String) (Array Nat))

private def Ready (n : Nat) (s : State) := ValidLabels s.1 ∧ Starts s.2.2 n s.1.body.size

theorem patterns (start : Labelled d) (ok : matchCalls records scope d = .ok (out,names)) : Labelled out := by
  unfold matchCalls at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨state,read,done⟩ := Result.bind_ok ok
    rw [←Array.forIn_toList] at read
    have final := progress Ready (i := 0) (by exact ⟨by simp [ValidLabels], Starts.empty _⟩) read (by
      rintro n site ⟨b,results,starts⟩ ⟨valid,loc⟩
      dsimp only
      split
      · rw [Result.ensures_bind]
        intro emitted ran
        have grew : ValidLabels emitted ∧ b.body.size < emitted.body.size := by
          have run := explained ran
          repeat' first
            | exact appended run valid rfl (by simp)
            | obtain ⟨_,_,run⟩ := Result.bind_ok run
            | split at run
            | contradiction
        simp only [pure_bind, Result.ensures_pure]
        exact ⟨grew.1,loc.push grew.2⟩
      · rw [Result.ensures_pure]
        refine ⟨?_,loc.push ?_⟩
        · intro item h; simpa using Nat.lt_succ_of_lt (valid item h)
        · simp)
    obtain ⟨body,results,starts⟩ := state
    cases (Prod.mk.inj (Except.ok.inj done)).1
    simp only [Nat.zero_add,Array.length_toList] at final
    obtain ⟨valid,mapping⟩ := final
    refine ⟨Nat.lt_of_lt_of_le start.entry mapping.count,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hit | extra
    · exact valid x hit
    · obtain ⟨⟨a,i⟩,old,rfl⟩ := List.mem_map.mp extra
      exact mapping.get (start.labels (a,i) old)
  · cases (Prod.mk.inj (Except.ok.inj ok)).1
    exact start

end ViveProofs.ControlFlow
