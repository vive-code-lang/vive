-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Resolution.Sites
import ViveProofs.Parser.Layout.Transform

/-! Each braced token from line expansion or a stack transition
    retains a site of its input stream. A line terminator originates
    at its first authored token, even through code resolution. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface
open Vive.Surface.Frame.Logical.Layout (Ending)

def Anchored (site : Site) : Ending → Prop
  | .complete => True
  | .semi at_ => at_ = site
  | .block t | .binding t => t.toSite = site

theorem Printed.anchored (h : Printed path ts codes flag i j e) (live : i+1 < ts.size) :
    Anchored ts[i]!.toSite e.ending := by
  obtain ⟨hit,line,_,resolved,emit⟩ := h.expanded
  have placed := (resolved.origin h.extent live).2
  have own := emit.anchored
  cases ending : e.ending with
  | complete => trivial
  | semi site => simp only [ending,Emission.Anchored] at own; exact own.trans placed
  | block t | binding t =>
    simp only [ending,Emission.Anchored] at own
    exact (congrArg Token.toSite own).trans placed

theorem Printed.sites (h : Printed path ts codes flag i j e) (live : i+1 < ts.size) (src : Sites p ts.toList) :
    Sites p (spelling e) := by
  obtain ⟨_,line,_,resolved,row⟩ := h.expanded
  have contents := row.sites (resolved.sites (src.extract _ _)) (resolved.origin h.extent live).1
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

theorem Rows.sites (h : Rows path ts codes flag i level parents out) (ne : 0 < ts.size) (src : Sites p ts.toList) :
    Sites p out := by
  induction h with
  | done =>
    have last := src.last ne
    simp [closes_sites last,brace,last]
  | @delimiter i _ _ _ _ _ live _ _ _ ih =>
    have t := src.item (i:=i) (by omega)
    by_cases sep : ts[i]!.text = "\n" <;> simp [separator,sep,closes_sites t,t,ih]
  | @line i _ _ _ _ _ _ _ live _ _ row _ ih =>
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
