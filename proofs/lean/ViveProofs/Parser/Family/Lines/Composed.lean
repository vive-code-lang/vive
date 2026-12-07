-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Templates
import ViveProofs.Parser.Family.Lines.Projection.Selection
import ViveProofs.Parser.Family.Composed.Emission

/-! A child uses its parent's physical source and its own lexical
    scope. Both parent-resolved and literal operands remain single
    lines through arbitrarily nested static tables. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Composed (Task Piece Child all extend)

private theorem added {v : Array String} (env : Environment parent) (values : Written v.toList) : Environment (extend b parent v) := by
  apply many env
  rintro ⟨k,x⟩ mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp mem).1
  have value := List.mem_of_getElem? (List.getElem?_zip_eq_some.mp hit).2
  obtain ⟨key,seen,rfl⟩ := List.mem_map.mp value
  cases found : parent[key]? with
  | none => exact values key seen
  | some x => exact env key x found

def Supplies : Task → Prop
  | .copies b env vs => Written b.body.rows.toList ∧ Environment env ∧ ∀ v ∈ vs, Written v.toList
  | .rows b env _ => Written b.rows.toList ∧ Environment env

private theorem child (h : Child codes path b env i sub) (live : i < b.rows.size) (input : Written b.rows.toList)
    (scope : Environment env) (books : Projection.Books codes) : Supplies (all sub env) := by
  refine ⟨?_,scope,?_⟩
  · intro s mem
    obtain ⟨j,idx,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
    obtain ⟨_,eq⟩ := h.member live idx
    rw [eq]
    exact kept (input _ (Array.mem_toList_iff.mpr (Array.getElem_mem _)))
  · obtain ⟨root,src,rfl⟩ := h
    obtain ⟨_,scan,_,header_,_⟩ := src.source_header (by simpa [Composed.relative] using live)
    exact Projection.named_header header_ books (stream scan)

private theorem trace (h : Composed.Trace r task mode rows) (books : Projection.Books r.writer.codes)
    (input : Supplies task) (written : ∀ {body env i prior xs}, r.piece body env i prior xs →
      Single body.rows[i]! → Environment env → OutputRows xs) : OutputRows rows := by
  induction h with
  | empty | end_ => simp [OutputRows]
  | copy _ _ _ first ih =>
    obtain ⟨rows,env,vs⟩ := input
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp vs
    exact (first ⟨rows,added env one⟩).append (ih ⟨rows,env,tail⟩)
  | emit _ _ emitted _ _ ih => exact (written emitted (input.1.at_ _) input.2).append (ih input)
  | nest live _ block_ _ _ _ _ inner ih =>
    exact ((inner (child block_ live input.1 input.2 books)).append (marks _ _ _)).append (ih input)

theorem repeated (call : Declared.Document (Declared.Application origin fs false) path src n u)
    (defs : Providers fs) (books : Projection.Books codes) (h : Composed.Expanded codes u k mode rows) : OutputRows rows := by
  obtain ⟨body_,_,walk,_,rfl⟩ := h
  have center : OutputRows body_ := by
    apply trace walk books ⟨defs _ _ call.resolves.1,arguments call⟩
    rintro body env i prior xs ⟨r,copy,rfl⟩ line scope x hit
    rw [List.mem_singleton.mp hit]
    change Single r.text
    exact substituted copy line (by decide : Single "") scope.scoped_
  exact ((marks _ _ _).append center).append (marks _ _ _)

theorem composed (h : Composed.Trace (Composed.declarations codes path fs mask) task mode rows) (defs : Providers fs)
    (books : Projection.Books codes) (input : Supplies task) : OutputRows rows := by
  apply trace h books input
  intro body env i prior xs item line scope
  cases item with
  | row _ copy =>
    intro x hit
    rw [List.mem_singleton.mp hit]
    exact substituted copy line (by decide : Single "") scope.scoped_
  | named _ _ used made =>
    rcases made with ⟨_,expanded⟩ | ⟨_,flat⟩
    · exact repeated used defs books expanded
    · exact named used defs flat

theorem instances (src : Block path lines start b) (input : Written lines.toList) (defs : Providers fs)
    (books : Projection.Books codes) (plan : Composed.Plan codes path fs mask b mode rows) : OutputRows rows := by
  have values := block src
  obtain ⟨_,_,_,part⟩ := src
  exact composed plan defs books ⟨body input part,by intro k v eq; simp at eq,values⟩

end Lines

end ViveProofs.Parser.Family
