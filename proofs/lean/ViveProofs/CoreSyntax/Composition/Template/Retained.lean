-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Template.Verification
import ViveProofs.Parser.Family.Expansion.Source

/-! Each concrete table or map survives in the expansion as an
    unbroken span of the ordinary leaves. Explicit block placement
    maps those leaves to the final text and source sites. -/
namespace ViveProofs.CoreSyntax.Composition.Template
open Parser.Family.Expansion (capturedRows)
open Grammar (Rules Rule Derives Vocabulary)
open Parser.Family.Pass (Document Event)
open Parser.Family.Fragment (Tree leaves Roots packed)
open Vive.Surface.Frame (ExpandedRow StaticBlock)

def first (events : List Event) (b : StaticBlock) (event member part : Nat) :=
  base Event.rows events event + (member*Parser.Family.Output.width b+1 + offset (parts b) part)

def interval (event : Event) (b : StaticBlock) (member part : Nat) (p : Part) :=
  picked b event.rows member (offset (parts b) part) p.source.length

structure Retained (sg cg : Rules) (trees : List Tree) (root : Nat) (name : String) (p : Part)
    (b : StaticBlock) (rs : List ExpandedRow) : Prop where
  length : rs.length = p.source.length
  grammar : Paired cg (symbolic sg cg b.family.names) (.ref name) (stream p.source) (stream (rs.map ExpandedRow.text))
  literal : ∀ (k : Nat) r, rs[k]? = some r → trees[root+k]? = some (.leaf r)
  written : leaves trees = leaves (trees.take root) ++ (rs ++ leaves (trees.drop (root+rs.length)))

theorem Verified.retained (h : Verified sg cg path text) (doc : Parser.Family.Pass.Document path text deps prepared src es last)
    (roots : Roots path prepared trees) (hit : es[k]? = some e) (select : e.cause = .selection b)
    (part : (parts b)[i]? = some p) (label : rule p = some name) (live : j < b.family.rows.size) :
    Retained sg cg trees (first es b k j i) name p b (interval e b j i p) := by
  have ev := List.mem_of_getElem? hit
  have stor : Storage b := ⟨p,List.mem_of_getElem? part,by simp [label]⟩
  obtain ⟨_,aligned⟩ := h.event doc ev select stor
  obtain ⟨⟨head,quiet⟩,pair⟩ := aligned.part part label j (List.mem_range.mpr live)
  have len := copy_span (doc.copied ev select).2 part live
  let pos := first es b k j i
  let rs := interval e b j i p
  have width : rs.length = p.source.length := by
    simp only [rs,interval,picked,slice,List.length_take,List.length_drop]
    omega
  have original : (prepared.rows.toList.drop pos).take p.source.length = rs := by
    rw [doc.rows]
    exact portion Event.rows hit len
  have cut : ((Parser.Family.Fragment.inputs path prepared).drop pos).take p.source.length = rs :=
    ((Parser.Family.Fragment.adapted_rows _ _).window (original.symm ▸ head) (original.symm ▸ quiet)).trans original
  have keep := Parser.Family.Fragment.Series.retained roots (cut.symm ▸ (show Parser.Family.Fragment.Quiet rs from quiet))
  rw [cut,←width] at keep
  refine ⟨width,pair,?_,keep⟩
  intro u r hit
  have within : u < p.source.length := by
    rw [←width]
    exact (List.getElem?_eq_some_iff.mp hit).1
  have at_ : (Parser.Family.Fragment.inputs path prepared)[pos+u]? = some r := by
    change rs[u]? = some r at hit
    rwa [←cut,List.getElem?_take,if_pos within,List.getElem?_drop] at hit
  obtain ⟨t,tAt,root⟩ := Parser.Family.Fragment.Series.at_ roots at_
  cases root with
  | leaf => exact tAt
  | branch _ ready => exact (quiet r (List.mem_of_getElem? hit) ready.1).elim

theorem Retained.window (r : Retained sg cg trees root name p b rs) :
    slice (leaves trees) (leaves (trees.take root)).length p.source.length = rs := by
  rw [r.written,←r.length]
  simp [slice]

open Parser.Family.Fragment (blocks Ordinary)
open Vive.Surface.Frame.FamilyFragment.Body (closes followed)
open Vive.Surface.Frame.FamilyFragment.Body renaming place → placeRows, render → placedRows

def Emitted (path : String) (deps : Vive.Surface.Frame.TemplateScope) (prep : Vive.Surface.Frame.FamilyPass.Prepared) (trees : List Tree)
    (out : Vive.Surface.Frame.Expansion) :=
  ∃ order, placeRows path (leaves trees).toArray (blocks prep trees) = Except.ok order ∧
    capturedRows (some path) deps (placedRows (leaves trees).toArray order).toList = out

/-- Supplying a body after an ordinary instantiation can move its
    closing scope markers. All other leaves keep their order. -/
theorem Emitted.ordinary (h : Emitted path deps prep trees out) (plain : Ordinary trees) :
    ∃ ys : List ExpandedRow, capturedRows (some path) deps ys = out ∧ ys.Perm (leaves trees) ∧
      ys.filter (!closes ·) = (leaves trees).filter (!closes ·) ∧
      (followed (leaves trees).toArray = false → ys = leaves trees) := by
  obtain ⟨order,run,eq⟩ := h
  rw [plain.blocks] at run
  obtain ⟨perm,keep⟩ := Parser.Family.Fragment.unspliced run
  refine ⟨_,eq,perm,keep,fun no => ?_⟩
  simp [placeRows,no,bind,Except.bind,pure,Except.pure] at run
  subst order
  simp [placedRows]

theorem Verified.expansion (h : Verified sg cg path text) (output : Vive.Source.expandFrame (some path) text deps = .ok (some out)) :
    ∃ prepared src es last trees, Parser.Family.Pass.Document path text deps prepared src es last ∧
      Roots path prepared trees ∧ Emitted path deps prepared trees out ∧
      ∀ (k j i : Nat) e b p name, es[k]? = some e → e.cause = .selection b → (parts b)[i]? = some p →
        rule p = some name → j < b.family.rows.size →
        Retained sg cg trees (first es b k j i) name p b (interval e b j i p) := by
  obtain ⟨_,⟨_,prep,ts,trace,_,order,run,rfl⟩,eq⟩ := Parser.Family.Expansion.source_iff.mp output
  obtain ⟨_,_,_,doc⟩ := trace.declarations
  refine ⟨_,_,_,_,_,doc,trace.fragments,?_,fun _ _ _ _ _ _ _ a b c d l => h.retained doc trace.fragments a b c d l⟩
  exact ⟨order,run,eq⟩

end ViveProofs.CoreSyntax.Composition.Template
