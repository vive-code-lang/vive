-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Templates
import ViveProofs.Parser.Family.Lines.Projection.Expansion
import ViveProofs.Parser.Family.Composed.Emission

/-! A child uses its parent's physical source and its own lexical
    scope. Both parent-resolved and literal operands remain single
    lines through arbitrarily nested static tables. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Composed (Task Piece Child all extend)

private theorem added {v : Array String × Nat} (env : Environment parent.values) (values : Written v.1.toList) :
    Environment (extend b parent v).values := by
  apply many env
  rintro ⟨k,x⟩ mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp mem).1
  have value := List.mem_of_getElem? (List.getElem?_zip_eq_some.mp hit).2
  exact values x value

def Supplies : Task → Prop
  | .copies b env vs => Written b.body.rows.toList ∧ Environment env.values ∧ ∀ v ∈ vs, Written v.1.toList
  | .rows b env _ _ | .group b env => Written b.rows.toList ∧ Environment env.values

private theorem values (read : Composed.Action w b env i prev (some (first,d)))
    (scope : Environment env.values) (books : Projection.Books w.codes) : DirectiveValues d := by
  rcases read.chosen with group | choice
  · cases group
    simp [DirectiveValues,Vive.Surface.Frame.FamilyOutput.once,Written]
  cases choice with
  | loop _ _ use_ => exact Projection.selected use_ books scope
  | staged _ use_ => exact directiveValues use_ scope (by intro xs eq; cases eq; exact books)

theorem indexedRows {xs : List (Array String)} (valid : ∀ x ∈ xs, Written x.toList) :
    ∀ x ∈ xs.zipIdx, Written x.1.toList := by
  rintro ⟨v,i⟩ mem
  obtain ⟨_,_,eq⟩ := List.mem_zipIdx mem
  rw [eq]
  exact valid _ (List.getElem_mem _)

private theorem child (h : Child b first f sub) (input : Written b.rows.toList)
    (scope : Environment env.values) (valid : DirectiveValues (.rows f test)) : Supplies (all sub env) := by
  refine ⟨?_,scope,?_⟩
  · intro s mem
    obtain ⟨j,idx,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
    obtain ⟨_,eq⟩ := h.member idx
    rw [eq]
    exact kept (input _ (Array.mem_toList_iff.mpr (Array.getElem_mem _)))
  · obtain ⟨_,_,rfl⟩ := h
    exact indexedRows valid

private theorem catalog {w : Vive.Surface.Frame.FamilyOutput.Writer} {body : Vive.Surface.Frame.FamilyBody}
    (ok : w.project body env i stop = .ok out) (clean : Written body.rows.toList)
    (scope : Environment env.values) (books : Projection.Books w.codes) : OutputRows out.toList := by
  obtain ⟨title,read,_,_,_,plan,eq⟩ := Parser.Family.Projection.nested ok
  have text := substituted (Composed.copy_iff.mp read) (clean.at_ i) (by decide : Single "") scope.scoped_
  have rows : Written (Parser.Family.Projection.sourceRows body i stop title.text).toList := by
    intro s hit
    obtain ⟨j,live,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hit)
    obtain ⟨hi,cell⟩ := Parser.Family.Projection.rowAt live
    rw [cell]
    split
    · exact text
    · exact clean _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have produced := (Projection.file plan rows (by simp [OutputRows]) books scope).1
  rw [eq]
  intro x hit
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hit
  exact produced r mem

private theorem trace (h : Composed.Trace r task rows) (books : Projection.Books r.writer.codes)
    (input : Supplies task) (written : ∀ {body env i xs}, r.piece body env i xs →
      Single body.rows[i]! → Environment env.values → OutputRows xs) : OutputRows rows := by
  induction h with
  | empty | end_ => simp [OutputRows]
  | @marked _ _ xs _ ih =>
    cases xs with
    | nil => exact ih input
    | cons _ _ => exact ((enter _).append (ih input)).append (dedent _)
  | copy _ _ first ih =>
    obtain ⟨rows,env,vs⟩ := input
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp vs
    exact (first ⟨rows,added env one⟩).append (ih ⟨rows,env,tail⟩)
  | assembly _ _ _ emitted _ ih => exact (leafRows emitted input.1 input.2 books).append (ih input)
  | project _ _ _ _ made _ ih => exact (catalog made input.1 input.2 books).append (ih input)
  | emit _ _ _ _ emitted _ ih => exact (written emitted (input.1.at_ _) input.2).append (ih input)
  | @local_ _ _ _ _ _ name value _ _ read _ ih =>
    have valid := values read input.2 books
    exact ih ⟨input.1, many (xs:= [(name,value)]) input.2 (List.forall_mem_cons.mpr ⟨valid,by simp⟩)⟩
  | @nest i body _ _ _ _ _ _ before _ _ _ read block_ _ opening _ _ inner ih =>
    have valid := values read input.2 books
    have start : OutputRows before := by
      unfold Composed.Opening at opening
      split at opening
      · exact written opening (input.1.at_ _) input.2
      · simp [opening,OutputRows]
    have stop : OutputRows (Composed.closing (Composed.grouped body r.writer.mask i) (r.writer.site.getD (Composed.line body i))) := by
      unfold Composed.closing
      split
      · exact dedent _
      · simp [OutputRows]
    have inside := (inner (child block_ input.1 input.2 valid)).append stop
    exact (start.append inside).append (ih input)

theorem repeated (call : Declared.Document (Declared.Application origin fs false) path src n u)
    (defs : Providers fs) (books : Projection.Books codes) (h : Composed.Expanded codes path fs u k rows) : OutputRows rows := by
  obtain ⟨body_,walk,rfl⟩ := h
  have center : OutputRows body_ := by
    apply trace walk books ⟨defs _ _ call.resolves.1,arguments call⟩
    rintro body env i xs ⟨r,copy,rfl⟩ line scope x hit
    rw [List.mem_singleton.mp hit]
    change Single r.text
    exact substituted copy line (by decide : Single "") scope.scoped_
  exact ((beginFamily _ _).append center).append (dedent _)

theorem composed (h : Composed.Trace (Composed.declarations codes path fs mask) task rows) (defs : Providers fs)
    (books : Projection.Books codes) (input : Supplies task) : OutputRows rows := by
  apply trace h books input
  intro body env i xs item line scope
  cases item with
  | row _ copy =>
    intro x hit
    rw [List.mem_singleton.mp hit]
    exact substituted copy line (by decide : Single "") scope.scoped_
  | named _ _ _ used made =>
    rcases made with ⟨_,expanded⟩ | ⟨_,flat⟩
    · exact repeated used defs books expanded
    · exact named used defs flat

theorem instances (src : Block path lines start b) (input : Written lines.toList) (defs : Providers fs)
    (books : Projection.Books codes) (plan : Composed.Plan codes path fs mask b rows) : OutputRows rows := by
  have values := block src
  obtain ⟨_,_,_,part⟩ := src
  exact composed plan defs books ⟨body input part,by intro k v eq; simp at eq,indexedRows values⟩

end Lines

end ViveProofs.Parser.Family
