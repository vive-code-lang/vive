-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Resolution.Sites
import ViveProofs.Parser.Layout.Transform
import ViveProofs.Parser.Layout.Calls.Preservation

/-! Each braced token from line expansion or a stack transition
    retains a site of its input stream. A line terminator originates
    at its first authored token, even through code resolution. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface
open Vive.Surface.Frame.Logical.Layout (Ending)

open Vive.Surface.Frame.Logical (placeCalls placeFilterCall)

private theorem filter_head (line : Array Token) (nonempty : 0 < line.size) :
    0 < (placeFilterCall line).size ∧ (placeFilterCall line)[0]! = line[0]! := by
  unfold placeFilterCall
  split
  · exact ⟨nonempty,rfl⟩
  · rename_i k _
    have left : 0 < (line.extract 0 (k+1)).size := by simp; omega
    constructor
    · simpa only [Array.size_append] using Nat.lt_of_lt_of_le left (Nat.le_add_right _ _)
    · rw [getElem!_pos _ _ (by simp only [Array.size_append]; omega),Array.getElem_append_left left,
          Array.getElem_extract,getElem!_pos line 0 nonempty]

private theorem operation_sites (src : Sites p ts.toList) : Sites p (placeCalls ts).pop.toList := by
  intro t mem
  rw [Array.toList_pop] at mem
  rcases (Calls.preservation ts).member ((List.dropLast_sublist _).subset mem) with old | ⟨i,fit,_,_,rfl⟩
  · exact src _ old
  · exact src.item fit

private theorem filter_sites (line : Array Token) (src : Sites p line.toList) (ne : 0 < line.size) :
    Sites p (placeFilterCall line).toList := by
  unfold placeFilterCall
  split
  · exact src
  · rw [Array.toList_append,Sites.append]
    refine ⟨src.extract _ _, operation_sites ?_⟩
    rw [Array.push_toList, Sites.append]
    exact ⟨src.extract _ _, Sites.cons.mpr ⟨src.last ne,Sites.nil⟩⟩

def Anchored (site : Site) : Ending → Prop
  | .complete => True
  | .semi at_ => at_ = site
  | .block t | .binding t => t.toSite = site

private theorem arm_sites (line : Array Token) (value : Bool) (ne : 0 < line.size) :
    let out := Frame.Logical.Layout.armRow line value
    0 < out.size ∧ out[0]! = line[0]! ∧ ∀ p, Sites p line.toList → Sites p out.toList := by
  unfold Frame.Logical.Layout.armRow
  generalize (if value then Frame.Logical.Layout.Line.arrow line else none) = at_
  cases at_ with
  | none => exact ⟨ne,rfl,fun _ h => h⟩
  | some i =>
    dsimp only
    split
    · rename_i fit
      split
      · exact ⟨ne,rfl,fun _ h => h⟩
      · refine ⟨by simp,?_,?_⟩
        · rw [getElem!_pos _ _ (by simp),getElem!_pos line 0 ne,Array.getElem_insertIdx_of_lt _ (by omega)]
        · intro p old t hit
          rw [Array.toList_insertIdx,List.mem_insertIdx (by simp; omega)] at hit
          rcases hit with rfl | hit
          · simpa only [Site.token,getElem!_pos line (i+1) fit] using old.item fit
          · exact old _ hit
    · exact ⟨ne,rfl,fun _ h => h⟩

theorem Printed.anchored (h : Printed path ts codes value i j e) (live : i+1 < ts.size) :
    Anchored ts[i]!.toSite e.ending := by
  obtain ⟨hit,line,_,resolved,emit⟩ := h.expanded
  obtain ⟨ne,placed⟩ := resolved.origin h.extent live
  have placed := (congrArg Token.toSite (filter_head line ne).2).trans placed
  have arm := arm_sites (placeFilterCall line) value (filter_head line ne).1
  have placed := (congrArg Token.toSite arm.2.1).trans placed
  have own := emit.anchored
  cases ending : e.ending with
  | complete => trivial
  | semi site => simp only [ending,Emission.Anchored] at own; exact own.trans placed
  | block t | binding t =>
    simp only [ending,Emission.Anchored] at own
    exact (congrArg Token.toSite own).trans placed

theorem Printed.sites (h : Printed path ts codes value i j e) (live : i+1 < ts.size) (src : Sites p ts.toList) :
    Sites p (spelling e) := by
  obtain ⟨_,line,_,resolved,row⟩ := h.expanded
  have ne := (resolved.origin h.extent live).1
  have arm := arm_sites (placeFilterCall line) value (filter_head line ne).1
  have contents := row.sites (arm.2.2 _ (filter_sites line (resolved.sites (src.extract _ _)) ne)) arm.1
  have term := h.anchored live
  have first := src.item (i:=i) (by omega)
  unfold spelling
  cases end_ : e.ending with
  | complete => exact contents
  | semi site => simp only [end_,Anchored] at term; simp [semi,term,first,contents]
  | block t | binding t =>
    simp only [end_,Anchored] at term
    simp [opened,semi,term,first,contents]

private theorem closes_sites (at_ : p t.toSite) : Sites p (closes t k) := by
  intro s mem
  have same := List.eq_of_mem_replicate mem
  rw [same]
  exact at_

theorem Rows.sites (h : Rows path ts codes i level parents values out) (ne : 0 < ts.size) (src : Sites p ts.toList) :
    Sites p out := by
  induction h with
  | done =>
    have last := src.last ne
    simp [closes_sites last,brace,last]
  | @delimiter i _ _ _ _ _ _ live _ _ _ ih =>
    have t := src.item (i:=i) (by omega)
    by_cases sep : ts[i]!.text = "\n" <;> simp [separator,sep,closes_sites t,t,ih]
  | @line i _ _ _ _ _ _ _ _ live _ _ row _ ih =>
    have t := src.item (i:=i) (by omega)
    simp [closes_sites t,row.sites live src,ih]

theorem Braced.sites (h : Braced path ts codes result) (ne : 0 < ts.size) (src : Sites p ts.toList) :
    Sites p result.toList := by
  obtain ⟨_,rows,eq⟩ := h
  rw [eq]
  exact Sites.cons.mpr ⟨src.item ne,rows.sites ne src⟩

theorem Braced.origin (h : Braced path ts codes result) (ne : 0 < ts.size) (mem : t ∈ result.toList) :
    ∃ authored ∈ ts.toList, authored.toSite = t.toSite := h.sites ne (Sites.original _) t mem

end ViveProofs.Parser.Layout
