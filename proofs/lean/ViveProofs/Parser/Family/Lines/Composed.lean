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
    (ok : w.catalog body env i stop = .ok out) (clean : Written body.rows.toList)
    (scope : Environment env.values) (books : Projection.Books w.codes) : OutputRows out.toList := by
  rcases Composed.catalog ok with generated | ⟨title,members,labels,header,read,issued,output⟩
  rotate_left
  · have stamp (j : Nat) (r : ExpandedRow) (got : Composed.Stamped w.path body env j r) : Single r.text := by
      obtain ⟨raw,row,rfl⟩ := got
      change Single raw.text
      exact substituted row (clean.at_ j) (by decide : Single "") scope.scoped_
    have written := lookup (Lookup.expand_iff.mp issued) (Projection.lookupHeader (stamp i title header))
    rw [output]
    intro x hit
    rcases List.mem_append.mp hit with label | row
    · obtain ⟨s,member,rfl⟩ := List.mem_map.mp label
      exact written s member
    · obtain ⟨j,_,_,copied⟩ := read x row
      exact stamp j x copied
  obtain ⟨title,read,_,_,_,plan,eq⟩ := Parser.Family.Projection.nested generated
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

open Vive.Surface.Frame.FamilyOutput (State)

private def StateLines (s : State) :=
  OutputRows s.rows.toList ∧ Projection.Books s.books.codes

private theorem StateLines.entered {body : Vive.Surface.Frame.FamilyBody} (h : StateLines s) (ready : Composed.ReadsPrefix r s body env i p) :
    StateLines ⟨s.rows,p⟩ := by
  refine ⟨h.1,?_⟩
  unfold Composed.ReadsPrefix State.read at ready
  split at ready
  · exact Projection.advance h.1 h.2 ready
  · cases ready; exact h.2

private theorem StateLines.wrote {s : State} (h : StateLines s) (ok : OutputRows xs)
    (append : Output.Flow s.rows xs out) : StateLines ⟨out,s.books⟩ := by
  refine ⟨?_,h.2⟩
  change OutputRows out.toList
  rw [append]
  exact h.1.append ok

private def Pieces (r : Composed.Rules) :=
  ∀ {codes body env i start xs}, r.piece codes body env i start xs → Projection.Books codes →
    Single body.rows[i]! → Environment env.values → OutputRows xs

private theorem walkLines (h : Composed.Walk r task s t rows) (written : Pieces r)
    (input : Supplies task) (initial : StateLines s) : StateLines t := by
  induction h with
  | empty | end_ => exact initial
  | @marked body _ s mid _ _ ih =>
    let n := r.writer.site.getD (body.first+1)
    have start := initial.wrote (enter n) (Output.push_flow _ _)
    have done := ih input start
    refine ⟨?_,done.2⟩
    change OutputRows (Vive.Surface.Frame.FamilyOutput.closeCopy n (s.rows.size+1) mid.rows).toList
    unfold Vive.Surface.Frame.FamilyOutput.closeCopy
    split
    · rw [Array.toList_pop]
      exact fun x hit => done.1 x (List.dropLast_subset _ hit)
    · exact (done.wrote (dedent n) (Output.push_flow _ _)).1
  | copy _ _ first ih =>
    obtain ⟨rows,env,vs⟩ := input
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp vs
    exact ih ⟨rows,env,tail⟩ (first ⟨rows,added env one⟩ initial)
  | assembly _ ready _ _ emitted _ ih =>
    have here := initial.entered ready
    exact ih input (here.wrote (leafRows emitted input.1 input.2 here.2) (Output.flow_iff.mp rfl))
  | project _ ready _ _ _ made _ ih =>
    have here := initial.entered ready
    have issued := catalog made input.1 input.2 here.2
    exact ih input ⟨(here.wrote issued Array.toList_append).1, Projection.publish issued here.2⟩
  | emit _ ready _ _ _ emitted added _ ih =>
    have here := initial.entered ready
    have out := (here.wrote (written emitted here.2 (input.1.at_ _) input.2) added).1
    exact ih input ⟨out,Projection.emitted out here.2⟩
  | @local_ _ _ _ _ _ _ _ name value _ _ _ ready read _ ih =>
    have here := initial.entered ready
    have valid := values read input.2 here.2
    exact ih ⟨input.1, many (xs:= [(name,value)]) input.2 (List.forall_mem_cons.mpr ⟨valid,by simp⟩)⟩ here
  | nest _ ready read block_ _ opening pre _ _ inner ih =>
    have here := initial.entered ready
    have valid := values read input.2 here.2
    have start := here.wrote (by
      unfold Composed.Opening at opening
      split at opening
      · exact written opening here.2 (input.1.at_ _) input.2
      · simp [opening,OutputRows]) pre
    have inside := inner (child block_ input.1 input.2 valid) start
    apply ih input
    unfold Composed.endBlock
    split
    · exact inside.wrote (dedent _) (Output.push_flow _ _)
    · exact inside

private theorem trace (h : Composed.Trace r task rows) (books : Projection.Books r.writer.codes)
    (input : Supplies task) (written : Pieces r) : OutputRows rows := by
  obtain ⟨out,steps⟩ := h
  have rows_ := (walkLines steps written input ⟨by simp [State.start,OutputRows],books⟩).1
  change OutputRows out.rows.toList at rows_
  rwa [show out.rows.toList = rows from steps.executes.2] at rows_

theorem repeated (call : Declared.Document (Declared.Application origin fs false) path src n u)
    (defs : Providers fs) (books : Projection.Books codes) (h : Composed.Expanded codes path fs u k rows) : OutputRows rows := by
  obtain ⟨body_,walk,rfl⟩ := h
  have center : OutputRows body_ := by
    apply trace walk books ⟨defs _ _ call.resolves.1,arguments call⟩
    rintro _ body env i _ xs ⟨r,copy,rfl⟩ _ line scope x hit
    rw [List.mem_singleton.mp hit]
    change Single r.text
    exact substituted copy line (by decide : Single "") scope.scoped_
  exact ((beginFamily _ _).append center).append (dedent _)

theorem composed (h : Composed.Trace (Composed.declarations codes path fs mask) task rows) (defs : Providers fs)
    (books : Projection.Books codes) (input : Supplies task) : OutputRows rows := by
  apply trace h books input
  intro _ body env i _ xs item live line scope
  cases item with
  | row _ copy =>
    intro x hit
    rw [List.mem_singleton.mp hit]
    exact substituted copy line (by decide : Single "") scope.scoped_
  | named _ _ _ used made =>
    rcases made with ⟨_,expanded⟩ | ⟨_,flat⟩
    · exact repeated used defs live expanded
    · exact named used defs flat

theorem instances (src : Block path lines start b) (input : Written lines.toList) (defs : Providers fs)
    (books : Projection.Books codes) (plan : Composed.Plan codes path fs mask b rows) : OutputRows rows := by
  have values := block src
  obtain ⟨_,_,_,part⟩ := src
  exact composed plan defs books ⟨body input part,by intro k v eq; simp at eq,indexedRows values⟩

end Lines

end ViveProofs.Parser.Family
