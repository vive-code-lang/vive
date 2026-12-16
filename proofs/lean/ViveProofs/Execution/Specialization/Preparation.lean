-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Placement
import ViveProofs.Execution.Specialization.Headers
import ViveProofs.Execution.Specialization.Refusals

/-! Elaborating calls, projected operands and literals in a concrete body preserves its resolved keys. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open Elaboration Diagnostics
open Diagnostics.SourceRows (All loop substitute literalRows callRows)
variable {site : Line} {b : Elaboration.Builder}

abbrev Issuing (d : Proc) (b : Elaboration.Builder) := SourceRows.Ready d b (Holds d)

private theorem first (at_ : site.words.head? = some name) (free : name ∉ heads) : Fresh site := by
  obtain ⟨_,eq⟩ := List.head?_eq_some_iff.mp at_
  unfold Fresh
  rw [eq]
  exact free

private theorem fresh (mem : i ∈ byteLiteralOperands site) : 0 < i ∧ Fresh site := by
  unfold byteLiteralOperands at mem
  have h := (List.mem_filter.mp mem).1
  split at h <;> simp at h
  all_goals exact ⟨by omega,first (by assumption) (by decide)⟩

private theorem head_set (i) (pos : 0 < i) (ws : List String) : (ws.set i name).headD "" = ws.headD "" := by
  cases i <;> cases ws <;> first | contradiction | rfl

private theorem literals (parent : Holds d site) (initial : Issuing d b)
    (ok : forIn (byteLiteralOperands site) ⟨b,site⟩ (substitute d site) = .ok out) :
    Issuing d out.1 ∧ Holds d out.2 := by
  have ready := loop (fun s => (Issuing d s.1 ∧ Holds d s.2) ∧ s.2.words.headD "" = site.words.headD "") ok ⟨⟨initial,parent⟩,rfl⟩ (by
    rintro i mem ⟨b,ln⟩ ⟨⟨prior,_⟩,same⟩
    unfold Ensures
    intro _ run
    obtain ⟨⟨b',name⟩,hit,run⟩ := bind_ok run
    cases Except.ok.inj run
    obtain ⟨pos,clear⟩ := fresh mem
    have same_ := (head_set (name:=name) _ pos ln.words).trans same
    refine ⟨⟨literalRows (inserts d _) prior hit,Ground.plain ?_⟩,same_⟩
    change (ln.words.set i name).headD "" ∉ heads
    rw [same_]
    exact clear)
  exact ready.1

private theorem line (alias_ : Aliases d) (parent : Holds d site) (prior : Issuing d b)
    (ok : prepareLine p scope methods d vis matches_ b pc site = .ok out) : Issuing d out := by
  unfold prepareLine at ok
  obtain ⟨inv,_,ok⟩ := bind_ok ok
  cases inv with
  | some v => exact callRows (inserts d _) (inserts d _) prior (by simpa only [bind_pure] using ok)
  | none =>
    simp only [pure_bind] at ok
    obtain ⟨_,run,ok⟩ := bind_ok ok
    obtain ⟨before,lit⟩ := literals parent prior run
    obtain ⟨⟨places,ln⟩,resolve,done⟩ := bind_ok ok
    obtain ⟨kept,updated⟩ := operation alias_ lit before.1 resolve
    cases Except.ok.inj done
    exact (before.places kept).entryLoans.addLine updated

private theorem prior (alias_ : Aliases d) (ground_ : Grounded d) (n : Nat) (bound : n ≤ d.body.size)
    (ok : Instructions.prior (Preparation.step p scope methods d names_) d.body
      (Preparation.initial d) n = .ok (last,starts)) : Issuing d last := by
  induction n generalizing last starts with
  | zero => cases ok; exact ⟨All.empty,All.empty,All.empty,.empty⟩
  | succ i ih =>
    rw [Instructions.prior_next] at ok
    obtain ⟨⟨b,xs⟩,before,ok⟩ := bind_ok ok
    obtain ⟨buf,read,result⟩ := bind_ok ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj result)
    have in_ : i < d.body.size := bound
    have parent : Holds d d.body[i]! := by rw [getElem!_pos d.body i in_]; exact ground_ _ (Array.getElem_mem in_)
    exact (line alias_ parent (ih (by omega) before) (ControlFlow.explained read)).schedule

private theorem lines (alias_ : Aliases d) (rows : Grounded d) (ok : prepareLines p scope methods d names_ = .ok (last,starts)) :
    Issuing d last := by
  rw [Preparation.read_eq, Instructions.fold_eq] at ok
  exact prior alias_ rows _ (Nat.le_refl _) ok

private theorem finished {b : Elaboration.Builder} (values : All (Holds d) b.initializers)
    (body : All (Holds d) b.lines) : Grounded (b.finish d d.locals starts).decl := by
  let out := (b.finish d d.locals starts).decl
  have roles : layout d ⊆ layout out := by
    simp only [out,Elaboration.Builder.finish,PlaceOperands.finish,Id.run,bind,pure,Id.instMonad,
      layout,List.map_append,←List.append_assoc]
    exact fun _ mem => List.mem_append_left _ mem
  have found : All (Holds d) out.body := normalized (All.append.mpr ⟨values,body⟩)
  intro ln mem
  exact (found ln mem).mono (fun _ word => visible_iff.mpr (roles (visible_iff.mp word)))

theorem prepared (alias_ : Aliases d) (source : Grounded d) (ok : Elaboration.prepare p scope methods d {} = .ok e) :
    Grounded e.decl := by
  unfold Elaboration.prepare Elaboration.prepareWithLabels at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨⟨b,_⟩,prep,ok⟩ := bind_ok ok
    obtain ⟨places,_,ok⟩ := bind_ok ok
    obtain ⟨_,_,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    have issued := lines alias_ source prep
    exact finished (b := {b with toBuilder := places}) issued.2.2.1 issued.2.1
  cases ok
  exact source

theorem resolver {s : Diagnostics.Sites.Path o} (ok : Batch o.source.procs) (aliases : Aliases s.input) :
    Grounded s.prepared.decl := by
  obtain ⟨match_,names_,rows⟩ := matching (s:=s) ok
  have done := s.prepare
  rw [match_, names_] at done
  exact prepared aliases rows done

end ViveProofs.Execution.Specialization
