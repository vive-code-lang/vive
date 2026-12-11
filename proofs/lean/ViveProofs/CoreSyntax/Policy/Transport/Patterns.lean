-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Transport.Line
import ViveProofs.Diagnostics.SourceRows.Origin

/-! A match emits a direct invocation followed by its case tests.
    Ordinary source rows between matches stay in order with their
    original contents and annotations. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core Check
open Diagnostics.SourceRows (loop)

inductive Group (site : Line) : List Line → Prop where
  | kept : Group site [site]
  | matched (spelling : site.words = "match call" :: target :: args)
      (output : head.content = .text ("call" :: target :: words))
      (me : metadata head = metadata site) : Group site (head :: rest)

inductive Groups : List Line → List Line → Prop where
  | nil : Groups [] []
  | next : Group site part → Groups xs ys → Groups (site :: xs) (part ++ ys)

theorem Groups.refl (xs) : Groups xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .next .kept ih

private theorem variant (ok : Syntax.Variants.matchValue records base site name args = .ok out) :
    ∃ ys, out.body.toList = base.body.toList ++ ys := by
  simp only [Syntax.Variants.matchValue,pure_bind] at ok
  repeat' first
    | split at ok
    | obtain ⟨_,read,ok⟩ := Result.bind_ok ok
    | contradiction
  all_goals
    cases Except.ok.inj ok
    exact loop (fun p : Proc => ∃ ys, p.body.toList = base.body.toList ++ ys) read ⟨[],by simp⟩ (by
      rintro ⟨⟨tag,payload,hit⟩,i⟩ _ s ⟨ys,eq⟩
      rw [Result.ensures_pure]
      simp only [ControlFlow.Yields,Array.push,List.concat_eq_append,eq,List.append_assoc]
      exact ⟨_,rfl⟩)

private theorem emitted {rows : Array Line} (run : Syntax.Variants.matchValue records input site held arms = .ok out)
    (source : site.words = "match call" :: spec :: args)
    (inserted : input.body = rows.push row)
    (called : ∃ names, row.content = .text ("call" :: spec :: names)) (same : metadata row = metadata site) :
    ∃ part, Group site part ∧ out.body.toList = rows.toList ++ part := by
  obtain ⟨ys,eq⟩ := variant run
  simp only [inserted,Array.push,List.concat_eq_append,List.append_assoc] at eq
  obtain ⟨_,words⟩ := called
  exact ⟨row::ys,.matched source words same,eq⟩

private abbrev State := MProd Proc (MProd (Std.HashSet String) (Array Nat))

private theorem gather {xs : List Line} {step : Line → State → Result (ForInStep State)}
    (each : ∀ site b, Result.Ensures (ControlFlow.Yields (fun out : State =>
      ∃ part, Group site part ∧ out.1.body.toList = b.1.body.toList ++ part)) (step site b))
    (ok : forIn xs b step = .ok out) : ∃ ys, Groups xs ys ∧ out.1.body.toList = b.1.body.toList ++ ys := by
  induction xs generalizing b with
  | nil => cases Except.ok.inj ok; exact ⟨[],.nil,by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨next,seen,rest⟩ := Result.bind_ok ok
    have done := each x b
    unfold Result.Ensures at done
    have r := done next seen
    cases next with
    | done _ => contradiction
    | yield s =>
      obtain ⟨part,g,new_⟩ := r
      obtain ⟨ys,tail,stop⟩ := ih rest
      exact ⟨part ++ ys,.next g tail,by rw [stop,new_,List.append_assoc]⟩

theorem matched (ok : matchCalls records scope d = .ok (out,names)) : Groups d.body.toList out.body.toList := by
  unfold matchCalls at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨state,read,done⟩ := Result.bind_ok ok
    rw [←Array.forIn_toList] at read
    obtain ⟨ys,groups,eq⟩ := gather (ok:=read) (by
      rintro site ⟨b,results,starts⟩
      dsimp only
      split
      · rename_i target args form
        rw [Result.ensures_bind]
        intro proc ran
        have done : ∃ part, Group site part ∧ proc.body.toList = b.body.toList ++ part := by
          have run := ControlFlow.explained ran
          repeat' first
            | exact emitted run form rfl ⟨_,rfl⟩ rfl
            | obtain ⟨_,_,run⟩ := Result.bind_ok run
            | split at run
            | contradiction
        simp only [pure_bind,Result.ensures_pure]
        exact done
      · rw [Result.ensures_pure]
        exact ⟨[site],.kept,by simp⟩)
    obtain ⟨body,results,starts⟩ := state
    cases (Prod.mk.inj (Except.ok.inj done)).1
    change body.body.toList = ys at eq
    exact eq.symm ▸ groups
  · cases (Prod.mk.inj (Except.ok.inj ok)).1
    exact .refl _

end ViveProofs.CoreSyntax.Policy.Transport
