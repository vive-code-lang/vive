-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Authorship.Aligned
import ViveProofs.Parser.Family.Authorship.Template
import ViveProofs.Parser.Family.Composed.Reader

/-! A nested copy keeps the source ordinal obtained by adding its
    parent's start to the child interval. Repeated selection, named
    application, and mode restoration preserve a valid authored
    location for every emitted row. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files Texts)
open Vive.Surface.Frame (RowOrigin ExpandedRow DeclarationFamily DeclarationFamilies FamilyBody)
namespace Authorship
open CoreSyntax.Comments (Input)
open Composed (line Task Piece Child)

def Captured (src : String) (body : FamilyBody) :=
  Padded body ∧ ∀ j, (live : j < body.rows.size) → ∃ raw, Field src (line body j) raw ∧ raw.length = body.rows[j].length

private theorem region (part : Body lines first body) (input : Input src lines) : Captured src body := by
  have := part.1
  subst first
  refine ⟨fun _ live => Assembly.aligned part live,?_⟩
  intro j live
  obtain ⟨raw,pos,len⟩ := part.authored input live
  exact ⟨raw,⟨Nat.zero_lt_succ _,pos⟩,len.symm⟩

theorem Captured.site (h : Captured text body) (live : i < body.rows.size) : Site text (line body i) := by
  obtain ⟨raw,pos,_⟩ := h.2 i live; exact ⟨raw,pos⟩

theorem Captured.nested (h : Captured text body) (live : i < body.rows.size) (child : Child codes path body env i b) :
    Captured text b.body := by
  refine ⟨padded child h.1,?_⟩
  intro j inside
  obtain ⟨at_,eq⟩ := child.member live inside
  obtain ⟨raw,pos,len⟩ := h.2 _ at_
  have hi := child.bounds live
  have loc : line body (b.body.first-body.first+j) = line b.body j := by unfold line; omega
  exact ⟨raw,loc ▸ pos,by rw [eq,Body.visible_length,len]⟩

theorem Captured.copy (h : Captured text body) (live : i < body.rows.size) (copy : Composed.Copy path body env i r) :
    Output.Located text body.rows[i] {number:=line body i} r := by
  have eq := Assembly.expandLine_iff.mpr copy
  rw [getElem!_pos body.rows i live] at eq
  obtain ⟨segs,_,map⟩ := ((Assembly.rendered_iff (h.1 i live)).mp eq).mapping
  obtain ⟨raw,pos,width⟩ := h.2 _ live
  exact ⟨raw,segs,pos.2,width,copy.origin.2,copy.origin.1,map⟩

private theorem piece (defs : Scope texts fs) (read : Captured text body) (home : (path,text) ∈ texts)
    (live : i < body.rows.size) (item : Piece path fs mask body env i prior rows) : All texts path rows := by
  cases item with
  | row _ hit =>
    intro x mem
    rw [List.mem_singleton.mp mem]
    exact located (read.copy live hit) (Nat.zero_lt_succ _) rfl home
  | named _ _ use_ made => exact named made defs use_.resolves.1 home (read.site live)

def template : Task → FamilyBody
  | .copies b .. => b.body
  | .rows body .. => body

private theorem trace (h : Composed.Trace codes path fs mask task prior rows)
    (source : Captured text (template task)) (defs : Scope texts fs) (home : (path,text) ∈ texts) : All texts path rows := by
  induction h with
  | empty | end_ => simp [All]
  | copy _ _ _ left right => exact (left source).append (right source)
  | emit live _ one _ _ rest => exact (piece defs source home live one).append (rest source)
  | nest live _ child _ _ _ inner rest =>
    exact ((inner (source.nested live child)).append (marks home (source.site live) _ _)).append (rest source)

theorem composed (h : Composed.Plan codes path fs mask b prior rows) (parent : Body lines i b.body)
    (input : Input text lines) (defs : Scope texts fs) (home : (path,text) ∈ texts) : All texts path rows :=
  trace h (region parent input) defs home

end Authorship

end ViveProofs.Parser.Family
