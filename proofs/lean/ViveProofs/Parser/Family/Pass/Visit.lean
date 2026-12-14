-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Pass.Step

/-! Both directions of the single-step correspondence. Successful
    execution gives a uniquely determined state after the event. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies StaticBlock)
open Vive.Surface.Frame.FamilyPass
open Vive.Surface.Frame.DeclarationFamily (Use)
open Vive.Core.Result (bind_ok)

namespace Pass
open Vive.Surface.Frame.FamilyOutput (named selected composed)

open Vive.Surface.Frame.CodeProjection (Prefix ProductInputs savedLayout)

private theorem savedLayout_eq (slots) : savedLayout lookup slots = lookup := by
  funext k
  unfold savedLayout
  split
  · rename_i cell hit; exact cell.get.property
  · rfl

theorem copies_eq (p : Prefix) (repeated : Bool) : p.codes repeated = p.codes := by
  simp only [Prefix.codes,ProductInputs.index,savedLayout_eq,ite_self]

theorem Step.run {hidden : Std.HashSet Nat} (ok : Collection.Mask hidden mask) (live : s.pos < lines.size)
    (h : Step path lines mask fs s e t) : visit path lines hidden fs s = .ok t := by
  simp only [visit,route_eq ok,copies_eq]
  cases h with
  | hidden at_ => rw [at_]; simp [append,copy,pure,Except.pure]
  | lookup at_ out =>
    have gen := (Lookup.expand_iff (out:=List.toArray _)).mpr out
    rw [at_]
    simp [gen,append,bind,Except.bind,pure,Except.pure]
  | project at_ made => rw [at_]; dsimp only; rw [made]; rfl
  | definition at_ extent => rw [at_]; dsimp only; rw [Body.limit_iff.mpr extent]; rfl
  | instance_ at_ call flat emit state =>
    have made := Output.named_iff.mpr ⟨_,emit,state⟩
    rw [at_]; dsimp only
    rw [Declared.application_iff.mpr call]
    simp only [bind,Except.bind,if_neg (mt Composed.loops_iff.mp flat),made]; rfl
  | repeated at_ call loops index emit state =>
    have made := Composed.expanded_iff.mpr ⟨_,emit,state⟩
    rw [at_]; dsimp only
    rw [Declared.application_iff.mpr call]
    simp only [bind,Except.bind,if_pos (Composed.loops_iff.mpr loops),index,made]; rfl
  | iteration at_ index family body made =>
    rw [at_]; dsimp only
    unfold copy at family
    simp only [index,iteration_iff.mpr family,Body.read_iff.mpr body,bind,Except.bind,masked_eq ok,Composed.built_iff.mpr made]
    rfl
  | selection at_ block plain emit state =>
    have made := Output.selected_iff.mpr ⟨_,emit,state⟩
    rw [at_]; dsimp only
    rw [(Block.read_iff live).mpr block]
    simp only [bind,Except.bind,masked_eq ok,if_neg (mt Composed.needed_iff.mp plain),made]; rfl
  | instances at_ block nested index made =>
    rw [at_]; dsimp only
    rw [(Block.read_iff live).mpr block]
    simp only [bind,Except.bind,masked_eq ok,if_pos (Composed.needed_iff.mpr nested),index,Composed.built_iff.mpr made]; rfl
  | assembly at_ picked indexed emits =>
    simp only [at_,picked,indexed,bind,Except.bind,Staged.render_iff.mpr emits]; rfl
  | literal at_ plain state => simp only [at_,plain,←Output.flow_iff.mpr state]; rfl

theorem visit_iff (ok : Collection.Mask hidden mask) (live : s.pos < lines.size) :
    visit path lines hidden fs s = .ok t ↔ ∃ e, Step path lines mask fs s e t := by
  refine ⟨?_,fun ⟨_,h⟩ => h.run ok live⟩
  intro h
  simp only [visit,route_eq ok,copies_eq] at h
  cases at_ : route mask lines s.pos <;> rw [at_] at h
  case hidden =>
    cases h
    have step := Step.hidden (s:=s) (path:=path) (fs:=fs) at_
    simp only [append,copy] at step
    exact ⟨_,step⟩
  case lookup =>
    obtain ⟨rows,read,eq⟩ := bind_ok h
    cases eq
    have step := Step.lookup (fs:=fs) at_ (Lookup.expand_iff.mp read)
    simp only [append,←Array.toList_map,Array.toArray_toList] at step
    exact ⟨_,step⟩
  case project =>
    obtain ⟨_,made,end_⟩ := bind_ok h
    cases end_
    exact ⟨_,.project at_ made⟩
  case definition =>
    cases h
    exact ⟨_,.definition at_ (Body.limit_extent lines _ (Vive.Surface.Frame.FamilyDirective.assembly lines[s.pos]!.toSubstring))⟩
  case instance_ =>
    obtain ⟨u,call,pass⟩ := bind_ok h
    have used := Declared.application_iff.mp call
    split at pass
    · obtain ⟨books,index,pass⟩ := bind_ok pass
      obtain ⟨buf,emit,end_⟩ := bind_ok pass
      obtain ⟨_,plan,flow⟩ := Composed.expanded_iff.mp emit
      cases end_
      exact ⟨_,.repeated at_ used (Composed.loops_iff.mp (by assumption)) index plan flow⟩
    · simp only [pure_bind] at pass
      obtain ⟨buf,emit,end_⟩ := bind_ok pass
      obtain ⟨_,plan,flow⟩ := Output.named_iff.mp emit
      cases end_
      exact ⟨_,.instance_ at_ used (mt Composed.loops_iff.mpr (by assumption)) plan flow⟩
  case iteration =>
    obtain ⟨books,index,h⟩ := bind_ok h
    obtain ⟨f,family,h⟩ := bind_ok h
    obtain ⟨body,read,h⟩ := bind_ok h
    obtain ⟨buf,made,eq⟩ := bind_ok h
    cases eq
    rw [masked_eq ok] at made
    exact ⟨_,.iteration at_ index (iteration_iff.mp family) (Body.read_iff.mp read) (Composed.built_iff.mp made)⟩
  case selection =>
    obtain ⟨u,call,pass⟩ := bind_ok h
    have block := (Block.read_iff live).mp call
    rw [masked_eq ok] at pass
    split at pass
    · obtain ⟨books,index,emit⟩ := bind_ok pass
      obtain ⟨rows,made,eq⟩ := bind_ok emit
      cases eq
      exact ⟨_,.instances at_ block (Composed.needed_iff.mp (by assumption)) index (Composed.built_iff.mp made)⟩
    · obtain ⟨buf,emit,eq⟩ := bind_ok pass
      cases eq
      obtain ⟨rs,plan,flow⟩ := Output.selected_iff.mp emit
      exact ⟨_,.selection at_ block (mt Composed.needed_iff.mpr (by assumption)) plan flow⟩
  case literal =>
    cases site : Vive.Surface.Frame.FamilyAssembly.leafEnd? lines s.pos <;> simp only [site] at h
    · cases h; exact ⟨_,.literal at_ site (Output.flow_iff.mp rfl)⟩
    · obtain ⟨_,books,h⟩ := bind_ok h
      obtain ⟨_,rows,eq⟩ := bind_ok h
      cases eq
      exact ⟨_,.assembly at_ site books (Staged.render_iff.mp rows)⟩

end Pass

end ViveProofs.Parser.Family
