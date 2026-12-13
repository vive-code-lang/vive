-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Ports
import ViveProofs.Parser.Headers.Groups

/-! Outputs may inherit names and types from the input section.
    Failure places record the optional annotation before resolution. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Cursor)
open Vive.Surface.Frame (PlaceTypes anonymousResult)
open Vive.Surface.Frame.Logical (headerEnd bodyMarkers Parameter FailurePlace Ports ExitTypes results failures failureGroup failureFields readPorts)
open Declarations (Series manyWhile_iff)

def NamedResults (stop : List String) (types : ExitTypes) (s : Cursor) (ps : List Parameter) (t : Cursor) :=
  ∃ xs u, Group stop (.results types.known) types.defaults s xs u ∧
    (((token u).text ≠ "," ∧ xs = ps ∧ u = t) ∨
      ((token u).text = "," ∧ ∃ more, Groups stop (.suffix types.known) types.defaults (advance u) more t ∧ xs ++ more = ps))

theorem NamedResults.span (h : NamedResults stop types s ps t) : Span s t := by
  rcases h with ⟨_,_,g,⟨_,_,rfl⟩ | ⟨_,_,rest,_⟩⟩
  · exact g.span
  · exact g.span.trans (Span.advance.trans rest.span)

theorem NamedResults.valid (h : NamedResults stop types s ps t) :
    ∀ x ∈ ps, Grammar.Lexical.Name x.name true ∧ x.mode = "" := by
  rcases h with ⟨_,_,g,⟨_,rfl,_⟩ | ⟨_,_,rest,rfl⟩⟩
  · exact g.valid
  · exact List.forall_mem_append.mpr ⟨g.valid,rest.valid⟩

def TypedResult (s : Cursor) (ps : List Parameter) (t : Cursor) :=
  ∃ ty, TypeWord [",","!","=","=>","<eof>"] s ty t ∧ [{name := anonymousResult, ty}] = ps

def Results (types : ExitTypes) (s : Cursor) (ps : List Parameter) (t : Cursor) :=
  if (token s).text = "=>" then
    ∃ ty, types.defaults.lookup anonymousResult = some ty ∧ [{name := anonymousResult, ty}] = ps ∧ s = t
  else if (token s).text = ":" then TypedResult (advance s) ps t
  else if (token s).text = "->" then NamedResults ["!","=","=>","<eof>"] types (advance s) ps t
  else [] = ps ∧ s = t

theorem results_iff : Reads (results types) s ps t ↔ Results types s ps t := by
  unfold Results
  by_cases value : (token s).text = "=>"
  · cases ht : types.defaults.lookup anonymousResult <;> simp [results,value,ht,and_assoc,exists_and_left]
  by_cases colon : (token s).text = ":"
  · simp [results,headerEnd,bodyMarkers,value,colon,accept_bind,typeWord_iff,TypedResult,and_assoc,exists_and_left]
  by_cases arrow : (token s).text = "->" <;>
    simp [results,headerEnd,bodyMarkers,value,colon,arrow,accept_bind,NamedResults,group_iff,parameters_iff,
      and_assoc,exists_and_left,exists_eq_left']

theorem Results.span (h : Results ty s ps t) : Span s t := by
  unfold Results at h
  split at h
  · obtain ⟨_,_,_,rfl⟩ := h; exact .refl
  split at h
  · obtain ⟨_,ty,_⟩ := h; exact Span.advance.trans ty.span
  split at h
  · exact Span.advance.trans h.span
  · rw [←h.2]; exact .refl

theorem Results.valid (h : Results ty s ps t) :
    ∀ x ∈ ps, (Grammar.Lexical.Name x.name true ∨ x.name = anonymousResult) ∧ x.mode = "" := by
  unfold Results at h
  split at h
  · obtain ⟨_,_,rfl,_⟩ := h; simp
  split at h
  · obtain ⟨_,_,rfl⟩ := h; simp
  split at h
  · intro x hx
    obtain ⟨valid,mode⟩ := h.valid x hx
    exact ⟨.inl valid,mode⟩
  · rw [←h.1]; simp

def ErrorGroup (types : ExitTypes) (outputs : List Parameter) (s : Cursor) (ps : List FailurePlace) (t : Cursor) :=
  ∃ ns u, Names ["!","=","=>","<eof>"] (.results types.known) s ns u ∧ ∃ ty v, Annotation ["!","=","=>","<eof>"] u ty v ∧
    failureFields types outputs ns ty = ps ∧ t = if (token v).text = "," then advance v else v

theorem errorGroup_iff : Reads (failureGroup types outs) s ps t ↔ ErrorGroup types outs s ps t := by
  simp [failureGroup,headerEnd,bodyMarkers,ErrorGroup,names_iff,annotation_iff,accept_bind,and_assoc,exists_and_left]
  constructor
  · rintro ⟨ns,u,name,ty,v,read,finish,rfl⟩
    refine ⟨ns,u,name,ty,v,read,rfl,?_⟩
    rcases finish with ⟨no,rfl⟩ | ⟨yes,rfl⟩ <;> simp_all
  · rintro ⟨ns,u,name,ty,v,read,rfl,end_⟩
    refine ⟨ns,u,name,ty,v,read,?_,rfl⟩
    split at end_ <;> simp_all

theorem ErrorGroup.span (h : ErrorGroup types outs s ps t) : Span s t := by
  obtain ⟨_,_,n,_,_,ty,_,rfl⟩ := h
  split
  · exact (n.span.trans ty.span).trans .advance
  · exact n.span.trans ty.span

theorem ErrorGroup.valid (h : ErrorGroup types outs s ps t) : ∀ x ∈ ps, Grammar.Lexical.Name x.1 true := by
  obtain ⟨_,_,ns,_,_,_,rfl,_⟩ := h
  intro x hx
  obtain ⟨n,mem,rfl⟩ := List.mem_map.mp hx
  exact ns.valid n mem

def moreError (s : Cursor) := (token s).text ≠ "!" ∧ (token s).text ≠ "=" ∧ (token s).text ≠ "=>" ∧ (token s).text ≠ "<eof>"

def refusalMarker (s : Cursor) := (token s).text = "!" ∧ (token s 1).text ≠ "{"

inductive Failure (types : ExitTypes) (outs : List Parameter) (s : Cursor) : List FailurePlace → Cursor → Prop
  | absent (no : ¬refusalMarker s) : Failure types outs s [] s
  | listed (kw : refusalMarker s) (first : ErrorGroup types outs (advance s) x u)
      (tail : Series moreError (ErrorGroup types outs) u xs t) : Failure types outs s (x ++ xs.flatten) t

theorem failure_iff : Reads (failures types outs) s ps t ↔ Failure types outs s ps t := by
  by_cases bound : (token s 1).text = "{"
  · simp [failures,bound,and_assoc,exists_and_left]
    constructor
    · rintro ⟨rfl,rfl⟩; exact .absent (fun kw => kw.2 bound)
    · intro h
      cases h with
      | absent _ => exact ⟨rfl,rfl⟩
      | listed kw _ _ => exact False.elim (kw.2 bound)
  simp [failures,bound,headerEnd,bodyMarkers,accept_bind,errorGroup_iff,manyWhile_iff errorGroup_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨kw,_,_,first,_,tail,rfl⟩)
    · exact .absent (fun kw => no kw.1)
    · exact .listed ⟨kw,bound⟩ first tail
  · intro h
    cases h with
    | absent no => exact .inl ⟨fun kw => no ⟨kw,bound⟩,rfl,rfl⟩
    | @listed x u xs _ kw first tail => exact .inr ⟨kw.1,x,u,first,xs.toArray,tail,rfl⟩

theorem Failure.span (h : Failure types outs s vals t) : Span s t := by
  cases h with
  | absent => exact .refl
  | listed _ first tail => exact (Span.advance.trans first.span).trans (tail.span (fun p => p.span))

theorem Failure.valid (h : Failure types outs s vals t) : ∀ x ∈ vals, Grammar.Lexical.Name x.1 true := by
  have rest {s xs t} (seq : Series moreError (ErrorGroup types outs) s xs t) :
      ∀ x ∈ xs.flatten, Grammar.Lexical.Name x.1 true := by
    induction seq with
    | stop => simp
    | next _ item _ ih => exact List.forall_mem_append.mpr ⟨item.valid,ih⟩
  cases h with
  | absent => simp
  | listed _ p ps => exact List.forall_mem_append.mpr ⟨p.valid,rest ps⟩

def Declared (defaults : PlaceTypes) (s : Cursor) (p : Ports) (t : Cursor) :=
  ∃ u, Groups [")"] .inputs defaults s p.declared u ∧ (token u).text = ")" ∧
    ∃ v, Results ⟨defaults,p.known⟩ (advance u) p.outputs v ∧
      Failure ⟨defaults,p.known⟩ p.outputs v p.failure t

theorem declared_iff : Reads (readPorts defaults) s ports t ↔ Declared defaults s ports t := by
  obtain ⟨args,outs,errs,index,rfl⟩ := ports
  simp [readPorts,Vive.Surface.Frame.Logical.readExits,Declared,parameters_iff,results_iff,failure_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,u,ps,cl,_,v,success,_,failure,rfl,rfl,rfl,_⟩
    exact ⟨u,ps,cl,v,success,failure⟩
  · rintro ⟨u,ps,cl,v,success,failure⟩
    exact ⟨_,u,ps,cl,_,v,success,_,failure,rfl,rfl,rfl,rfl⟩

theorem Declared.span (h : Declared defaults s p t) : Span s t := by
  obtain ⟨_,args,_,_,success,failure⟩ := h
  exact ((args.span.trans .advance).trans success.span).trans failure.span

theorem Declared.valid (h : Declared defaults s p t) :
    (∀ x ∈ p.declared, Grammar.Lexical.Name x.name true ∧ permitted .inputs x.mode) ∧
    (∀ x ∈ p.outputs, (Grammar.Lexical.Name x.name true ∨ x.name = anonymousResult) ∧ x.mode = "") ∧
    (∀ x ∈ p.failure, Grammar.Lexical.Name x.1 true) := by
  obtain ⟨_,args,_,_,success,failure⟩ := h
  exact ⟨args.valid,success.valid,failure.valid⟩

end ViveProofs.Parser.Headers
