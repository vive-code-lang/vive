-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Ports
import ViveProofs.Parser.Headers.Groups

/-! Outputs may inherit names and types from the input section.
    Failure places record the optional annotation before resolution. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Cursor)
open Vive.Surface.Frame (PlaceTypes anonymousResult)
open Vive.Surface.Frame.Logical (headerEnd bodyMarkers Parameter FailurePlace Ports ExitTypes memberPath groupResult typeSuffix results failures failureGroup failureFields readPorts)
open Declarations (Series manyWhile_iff)

def NamedResults (stop : List String) (types : ExitTypes) (s : Cursor) (ps : List Parameter) (t : Cursor) :=
  ((token s).text ∈ stop ∧ [] = ps ∧ s = t) ∨
  ((token s).text ∉ stop ∧ ∃ xs u, Group stop (.results types.known) types.defaults s xs u ∧
    (((token u).text ≠ "," ∧ xs = ps ∧ u = t) ∨
      ((token u).text = "," ∧ ∃ more, Groups stop (.suffix types.known) types.defaults (advance u) more t ∧ xs ++ more = ps)))

theorem NamedResults.span (h : NamedResults stop types s ps t) : Span s t := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,g,⟨_,_,rfl⟩ | ⟨_,_,rest,_⟩⟩
  · exact .refl
  · exact g.span
  · exact g.span.trans (Span.advance.trans rest.span)

theorem NamedResults.valid (h : NamedResults stop types s ps t) :
    ∀ x ∈ ps, Grammar.Lexical.Name x.name true ∧ x.mode = "" := by
  rcases h with ⟨_,rfl,_⟩ | ⟨_,_,_,g,⟨_,rfl,_⟩ | ⟨_,_,rest,rfl⟩⟩
  · simp
  · exact g.valid
  · exact List.forall_mem_append.mpr ⟨g.valid,rest.valid⟩

def TypedResult (s : Cursor) (ps : List Parameter) (t : Cursor) :=
  ∃ ty, TypeWord [",","!","=","=>","<eof>"] s ty t ∧ [{name := anonymousResult, ty}] = ps

def GroupResult (types : ExitTypes) (s : Cursor) :=
  ∃ path t, MemberPath s path t ∧
    (∀ tok, t.tokens[t.pos]? = some tok → tok.text ∉ ["<","[","@"]) ∧ ∃ n, MemberSlot types.known path n

theorem groupResult_iff : groupResult types.known s ↔ GroupResult types s := by
  simp only [GroupResult,←memberPath_iff,Reads,←memberSlot_iff,groupResult]
  cases h : memberPath s with
  | error => simp [h]
  | ok path t =>
    cases e : t.tokens[t.pos]? <;> cases k : types.known.member? path <;>
      simp [h,e,k,typeSuffix,and_assoc,exists_eq_left']

def ArrowType (types : ExitTypes) (s : Cursor) :=
  let first := (token s).text
  let next := (token s 1).text
  first = "&" ∨ next ∈ ["<","[","@"] ∨ (next = "." ∧ ¬GroupResult types s) ∨
    (next ∈ ["!","=","=>","<eof>"] ∧ types.known.contains first = false ∧ types.defaults.named.contains first = false ∧
      (first.front.isUpper ∨ (Vive.Core.TypeExpr.builtinAtom first).isSome))

theorem arrowType_iff : Reads (Vive.Surface.Frame.Logical.arrowType ["!","=","=>","<eof>"] types) s b t ↔
    s = t ∧ (b = true ↔ ArrowType types s) := by
  cases b <;> simp [Vive.Surface.Frame.Logical.arrowType, typeSuffix, ExitTypes.contains,
    ArrowType, ←groupResult_iff, and_assoc, or_assoc, exists_and_left]

def Results (types : ExitTypes) (s : Cursor) (ps : List Parameter) (t : Cursor) :=
  if (token s).text = "=>" then
    ∃ ty, types.defaults.lookup anonymousResult = some ty ∧ [{name := anonymousResult, ty}] = ps ∧ s = t
  else if (token s).text = "->" then
    if (token (advance s)).text = ":" then TypedResult (advance (advance s)) ps t
    else (ArrowType types (advance s) ∧ TypedResult (advance s) ps t) ∨
      (¬ArrowType types (advance s) ∧ NamedResults ["!","=","=>","<eof>"] types (advance s) ps t)
  else if (token s).text = ":" then TypedResult (advance s) ps t
  else [] = ps ∧ s = t

theorem results_iff : Reads (results types) s ps t ↔ Results types s ps t := by
  unfold Results
  by_cases value : (token s).text = "=>"
  · cases ht : types.defaults.lookup anonymousResult <;> simp [results,headerEnd,bodyMarkers,value,ht,and_assoc,exists_and_left]
  by_cases arrow : (token s).text = "->"
  · by_cases colon : (token (advance s)).text = ":" <;>
      simp [results,headerEnd,bodyMarkers,value,arrow,colon,accept_bind,typeWord_iff,arrowType_iff,TypedResult,NamedResults,
        reads_ite,group_iff,parameters_iff,and_assoc,exists_and_left,exists_eq_left']
    exact or_comm
  · by_cases colon : (token s).text = ":" <;>
      simp [results,headerEnd,bodyMarkers,value,arrow,colon,accept_bind,typeWord_iff,TypedResult,and_assoc,exists_and_left]

theorem Results.span (h : Results ty s ps t) : Span s t := by
  unfold Results at h
  split at h
  · obtain ⟨_,_,_,rfl⟩ := h; exact .refl
  split at h
  · split at h
    · obtain ⟨_,ty,_⟩ := h; exact Span.advance.trans (Span.advance.trans ty.span)
    · rcases h with ⟨_,h⟩ | ⟨_,h⟩
      · obtain ⟨_,ty,_⟩ := h; exact Span.advance.trans ty.span
      · exact Span.advance.trans h.span
  · split at h
    · obtain ⟨_,ty,_⟩ := h; exact Span.advance.trans ty.span
    · rw [←h.2]; exact .refl

theorem Results.valid (h : Results ty s ps t) :
    ∀ x ∈ ps, (Grammar.Lexical.Name x.name true ∨ x.name = anonymousResult) ∧ x.mode = "" := by
  unfold Results at h
  split at h
  · obtain ⟨_,_,rfl,_⟩ := h; simp
  split at h
  · split at h
    · obtain ⟨_,_,rfl⟩ := h; simp
    · rcases h with ⟨_,h⟩ | ⟨_,h⟩
      · obtain ⟨_,_,rfl⟩ := h; simp
      · intro x hx
        obtain ⟨valid,mode⟩ := h.valid x hx
        exact ⟨.inl valid,mode⟩
  · split at h
    · obtain ⟨_,_,rfl⟩ := h; simp
    · rw [←h.1]; simp

def ErrorGroup (types : ExitTypes) (outputs : List Parameter) (s : Cursor) (ps : List FailurePlace) (t : Cursor) :=
  ∃ ns u, Names ["=","=>","<eof>"] (.results types.known) s ns u ∧ ∃ ty v, Annotation ["=","=>","<eof>"] u ty v ∧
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

def moreError (s : Cursor) := (token s).text ≠ "=" ∧ (token s).text ≠ "=>" ∧ (token s).text ≠ "<eof>"

inductive Failure (types : ExitTypes) (outs : List Parameter) (s : Cursor) : List FailurePlace → Cursor → Prop
  | absent (no : (token s).text ≠ "!") : Failure types outs s [] s
  | listed (kw : (token s).text = "!") (first : ErrorGroup types outs (advance s) x u)
      (tail : Series moreError (ErrorGroup types outs) u xs t) : Failure types outs s (x ++ xs.flatten) t

theorem failure_iff : Reads (failures types outs) s ps t ↔ Failure types outs s ps t := by
  simp [failures,headerEnd,bodyMarkers,accept_bind,errorGroup_iff,manyWhile_iff errorGroup_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨kw,_,_,first,_,tail,rfl⟩)
    · exact .absent no
    · exact .listed kw first tail
  · intro h
    cases h with
    | absent no => exact .inl ⟨no,rfl,rfl⟩
    | @listed x u xs _ kw first tail => exact .inr ⟨kw,x,u,first,xs.toArray,tail,rfl⟩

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
