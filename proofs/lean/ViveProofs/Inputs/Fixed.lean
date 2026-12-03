-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Extract

/-! The returned mask gives the greatest justified positions for
    unique declaration names. The general equation also accounts
    for the validator's first-occurrence lookup on repeated names. -/
namespace ViveProofs.Inputs
open Vive.Core.FormalPlan

def has (t : Plan) (k : Edge) := k.2 ∈ (t.lookup k.1).getD []

theorem prune_eq (s : Summaries) (t : Plan) : prune s t = groups s (has t) := by
  classical
  unfold prune groups
  apply List.map_congr_left
  rintro ⟨n,rs⟩ _
  dsimp only
  unfold accepted slots
  congr 2
  apply List.filter_congr
  intro row _
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,decide_eq_true_eq,Contains,index_lookup]
  apply forall_congr'
  rintro ⟨n,i⟩
  cases h : t.lookup n <;> simp [has,h]

def Unique (s : Summaries) := (s.map Prod.fst).Nodup

theorem group_lookup (s : Summaries) : (groups s p).lookup n = (s.lookup n).map (slots p) := by
  induction s with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨k,rs⟩ := e
    cases eq : n == k <;> simp [groups,List.lookup,eq] at *; exact ih

private theorem row (hit : s.lookup n = some rs) : (n,rs) ∈ (s : Summaries) := by
  induction s with
  | nil => cases hit
  | cons r rest ih =>
    obtain ⟨k,rows⟩ := r
    by_cases eq : n = k
    · simp [eq,List.lookup] at hit
      simp [eq,hit]
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,show (n == k) = false by simpa using eq] using hit))

theorem Unique.lookup (unique : Unique s) (r : (n,rs) ∈ s) : s.lookup n = some rs := by
  induction s with
  | nil => cases r
  | cons h rest ih =>
    obtain ⟨k,rules⟩ := h
    obtain ⟨fresh,other⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp r with eq|m
    · cases eq; simp [List.lookup]
    · have neq : n ≠ k := fun a => fresh (List.mem_map.mpr ⟨_,m,a⟩)
      simpa [List.lookup,show (n == k) = false by simpa using neq] using ih other m

theorem source (hit : has (groups s p) k) : Provides s p k := by
  rw [has,group_lookup] at hit
  cases u : s.lookup k.1 <;> rw [u] at hit
  · cases hit
  obtain ⟨vs,r,all⟩ := slot_iff.mp hit
  exact ⟨vs,⟨_,row u,r⟩,all⟩

theorem produced (h : Unique s) : has (groups s p) k ↔ Provides s p k := by
  refine ⟨source,?_⟩
  rintro ⟨vs,⟨rs,w,m⟩,all⟩
  rw [has,group_lookup,h.lookup w]
  exact slot_iff.mpr ⟨vs,m,all⟩

def everything (s : Summaries) : Plan := s.map fun e => (e.1,e.2.map Prod.fst)

private theorem complete : groups s p = everything s ↔ ∀ k vs, RuleOf s k vs → Contains p vs := by
  classical
  unfold groups everything
  rw [List.map_inj_left]
  constructor
  · rintro h k vs ⟨rs,a,b⟩
    have same := congrArg (fun r => r.2.length) (h _ a)
    let keep := fun r : Nat × List Edge => decide (Contains p r.2)
    have len : (rs.filter keep).length = rs.length := by simpa [slots,keep] using same
    have eq := List.filter_sublist.eq_of_length len
    exact of_decide_eq_true (List.filter_eq_self.mp eq _ b)
  · rintro h ⟨n,rs⟩ m
    have hold : rs.filter (fun r => decide (Contains p r.2)) = rs :=
      List.filter_eq_self.mpr fun a b => decide_eq_true (h (n,a.1) a.2 ⟨rs,m,b⟩)
    simp [slots,hold]

private theorem shortcut (h : prune s (everything s) = everything s) : groups s (Possible s) = everything s := by
  rw [prune_eq] at h
  have ok : Justifies s (has (everything s)) := by
    intro k m
    apply source
    rw [h]
    exact m
  exact complete.mpr fun k vs r j m => ⟨_,ok,complete.mp h k vs r j m⟩

private theorem emptyAll (s : Summaries) :
    (!(everything s).any (fun row => !row.2.isEmpty)) = (flatten s).isEmpty := by
  induction s with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨n,rs⟩ := e
    cases rs <;> simp [everything,flatten,names] at *; exact ih

theorem solution (s : Summaries) :
    solve s = if (flatten s).isEmpty then [] else validated s (groups s (Possible s)) := by
  unfold solve
  change (if !(everything s).any (fun row => !row.2.isEmpty) then [] else
    if prune s (everything s) == everything s then everything s else validated s (supported s)) = _
  rw [emptyAll,fallback]
  split
  · rfl
  split
  · rename_i equal
    rw [shortcut (eq_of_beq equal),validated,if_pos equal]
  · rfl

theorem selected (unique : Unique s) :
    solve s = if (flatten s).isEmpty then [] else groups s (Possible s) := by
  have eq : has (groups s (Possible s)) = Possible s := by
    funext k
    exact propext ((produced unique).trans possible_iff.symm)
  simp only [solution,validated,prune_eq,eq,beq_self_eq_true,if_true]

theorem position_iff (h : Unique s) : has (solve s) k ↔ Possible s k := by
  rw [selected h]
  split
  · rename_i empty_
    have none_ : ¬ Possible s k := by
      intro yes
      obtain ⟨vs,rule,_⟩ := possible_iff.mp yes
      have hit := flat_iff.mpr rule
      rw [List.isEmpty_iff.mp empty_] at hit
      cases hit
    simp [has,List.lookup,none_]
  · exact (produced h).trans possible_iff.symm

end ViveProofs.Inputs
