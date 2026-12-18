-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Ports
import ViveProofs.Parser.Headers.Groups

/-! Outputs may inherit names and types from the input section.
    Failure places record the optional annotation before resolution. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Cursor)
open Vive.Surface.Frame (PlaceTypes anonymousResult)
open Vive.Surface.Frame.Logical (headerEnd bodyMarkers Parameter FailurePlace PlaceTable indexPlaces Ports ExitTypes results failures failureGroup failureFields spawnBound inferredResult readPorts)
open Declarations (Series manyWhile_iff)

def NamedResults (stop : List String) (types : ExitTypes) (s : Cursor) (ps : List Parameter) (t : Cursor) :=
  ∃ xs u, Group stop (.results types.known) types.defaults s xs u ∧
    (((token u).text ≠ "," ∧ xs = ps ∧ u = t) ∨
      (((token u).text = "," ∧ (token u).lexical) ∧ ∃ more, Groups stop (.suffix types.known) types.defaults (advance u) more t ∧ xs ++ more = ps))

theorem NamedResults.span (h : NamedResults stop types s ps t) : Span s t := by
  rcases h with ⟨_,_,g,⟨_,_,rfl⟩ | ⟨_,_,rest,_⟩⟩
  · exact g.span
  · exact g.span.trans (Span.advance.trans rest.span)

theorem NamedResults.valid (h : NamedResults stop types s ps t) :
    ∀ x ∈ ps, RoleName x.name ∧ x.mode = "" := by
  rcases h with ⟨_,_,g,⟨_,rfl,_⟩ | ⟨_,_,rest,rfl⟩⟩
  · exact g.valid
  · exact List.forall_mem_append.mpr ⟨g.valid,rest.valid⟩

def TypedResult (s : Cursor) (ps : List Parameter) (t : Cursor) :=
  ∃ ty, TypeWord [",","!","=","<body>","=>","<eof>"] s ty t ∧ [{name := anonymousResult, ty}] = ps

def Results (types : ExitTypes) (s : Cursor) (ps : List Parameter) (t : Cursor) :=
  if (token s).text = ":" then (token s).lexical ∧ TypedResult (advance s) ps t
  else if (token s).text = "->" then (token s).lexical ∧ NamedResults ["!","=","<body>","=>","<eof>"] types (advance s) ps t
  else [] = ps ∧ s = t

theorem results_iff : Reads (results types) s ps t ↔ Results types s ps t := by
  unfold Results
  by_cases colon : (token s).text = ":"
  · simp [results,headerEnd,bodyMarkers,colon,accept_bind,typeWord_iff,TypedResult,and_assoc,exists_and_left]
  by_cases arrow : (token s).text = "->" <;>
    simp [results,headerEnd,bodyMarkers,colon,arrow,accept_bind,NamedResults,group_iff,parameters_iff,
      and_assoc,exists_and_left,exists_eq_left']

theorem Results.span (h : Results ty s ps t) : Span s t := by
  unfold Results at h
  split at h
  · obtain ⟨_,_,ty,_⟩ := h; exact Span.advance.trans ty.span
  split at h
  · exact Span.advance.trans h.2.span
  · rw [←h.2]; exact .refl

theorem Results.valid (h : Results ty s ps t) :
    ∀ x ∈ ps, (RoleName x.name ∨ x.name = anonymousResult) ∧ x.mode = "" := by
  unfold Results at h
  split at h
  · obtain ⟨_,_,_,rfl⟩ := h; simp
  split at h
  · intro x hx
    obtain ⟨valid,mode⟩ := h.2.valid x hx
    exact ⟨.inl valid,mode⟩
  · rw [←h.1]; simp

def ErrorGroup (types : ExitTypes) (outputs : PlaceTable) (s : Cursor) (ps : List FailurePlace) (t : Cursor) :=
  ∃ ns u, Names ["!","=","<body>","=>","<eof>"] (.results types.known) s ns u ∧ ∃ ty v,
    Annotation ["!","=","<body>","=>","<eof>"] u ty v ∧
    ((token v).text ≠ "," ∧ v = t ∨ (token v).text = "," ∧ (token v).lexical ∧ advance v = t) ∧
    failureFields types outputs ns ty = ps

theorem errorGroup_iff : Reads (failureGroup types outs) s ps t ↔ ErrorGroup types outs s ps t := by
  simp [failureGroup,headerEnd,bodyMarkers,ErrorGroup,names_iff,annotation_iff,accept_bind,and_assoc,exists_and_left]

theorem ErrorGroup.span (h : ErrorGroup types outs s ps t) : Span s t := by
  rcases h with ⟨_,_,n,_,_,ty,(⟨_,rfl⟩ | ⟨_,_,rfl⟩),_⟩
  · exact n.span.trans ty.span
  · exact (n.span.trans ty.span).trans .advance

theorem ErrorGroup.valid (h : ErrorGroup types outs s ps t) : ∀ x ∈ ps, RoleName x.1 := by
  obtain ⟨_,_,ns,_,_,_,_,rfl⟩ := h
  intro x hx
  obtain ⟨n,mem,rfl⟩ := List.mem_map.mp hx
  exact ns.valid n mem

def moreError (s : Cursor) := (token s).text ≠ "!" ∧ (token s).text ≠ "=" ∧ (token s).text ≠ "<body>" ∧ (token s).text ≠ "=>" ∧ (token s).text ≠ "<eof>"

def refusalMarker (s : Cursor) := (token s).text = "!" ∧ (token s 1).text ≠ "{"

inductive Failure (types : ExitTypes) (outs : List Parameter) (s : Cursor) : List FailurePlace → Cursor → Prop
  | absent (no : ¬refusalMarker s) : Failure types outs s [] s
  | listed (kw : refusalMarker s ∧ (token s).lexical) (first : ErrorGroup types (indexPlaces outs) (advance s) x u)
      (tail : Series moreError (ErrorGroup types (indexPlaces outs)) u xs t) : Failure types outs s (x ++ xs.flatten) t

theorem failure_iff : Reads (failures types outs) s ps t ↔ Failure types outs s ps t := by
  by_cases bound : (token s 1).text = "{"
  · simp [failures,bound,and_assoc,exists_and_left]
    constructor
    · rintro ⟨rfl,rfl⟩; exact .absent (fun kw => kw.2 bound)
    · intro h
      cases h with
      | absent _ => exact ⟨rfl,rfl⟩
      | listed kw _ _ => exact False.elim (kw.1.2 bound)
  simp [failures,bound,headerEnd,bodyMarkers,accept_bind,errorGroup_iff,manyWhile_iff errorGroup_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨kw,written,_,_,first,_,tail,rfl⟩)
    · exact .absent (fun kw => no kw.1)
    · exact .listed ⟨⟨kw,bound⟩,written⟩ first tail
  · intro h
    cases h with
    | absent no => exact .inl ⟨fun kw => no ⟨kw,bound⟩,rfl,rfl⟩
    | @listed x u xs _ kw first tail => exact .inr ⟨kw.1.1,kw.2,x,u,first,xs.toArray,tail,rfl⟩

theorem Failure.span (h : Failure types outs s vals t) : Span s t := by
  cases h with
  | absent => exact .refl
  | listed _ first tail => exact (Span.advance.trans first.span).trans (tail.span (fun p => p.span))

theorem Failure.valid (h : Failure types outs s vals t) : ∀ x ∈ vals, RoleName x.1 := by
  have rest {s xs t} (seq : Series moreError (ErrorGroup types (indexPlaces outs)) s xs t) :
      ∀ x ∈ xs.flatten, RoleName x.1 := by
    induction seq with
    | stop => simp
    | next _ item _ ih => exact List.forall_mem_append.mpr ⟨item.valid,ih⟩
  cases h with
  | absent => simp
  | listed _ p ps => exact List.forall_mem_append.mpr ⟨p.valid,rest ps⟩

def Authority (s : Cursor) (a : Option Bool) (t : Cursor) :=
  if (token s).text = "!" then
    ((token s).lexical ∧ (token (advance s)).text = "{" ∧ (token (advance s)).lexical) ∧
    let u := advance (advance s)
    if (token u).text = "spawn" then
      ((token u).lexical ∧ (token (advance u)).text = "}" ∧ (token (advance u)).lexical) ∧ (token (advance (advance u))).text ≠ "!" ∧ some true = a ∧ advance (advance u) = t
    else ((token u).text = "}" ∧ (token u).lexical) ∧ (token (advance u)).text ≠ "!" ∧ some false = a ∧ advance u = t
  else none = a ∧ s = t

theorem authority_iff : Reads spawnBound s a t ↔ Authority s a t := by
  by_cases bang : (token s).text = "!" <;> by_cases grant : (token (advance (advance s))).text = "spawn" <;>
    simp [spawnBound,Authority,accept_bind,bang,grant,and_assoc,exists_and_left]
  all_goals repeat' first | split | solve | simp_all

theorem Authority.span (h : Authority s a t) : Span s t := by
  unfold Authority at h
  split at h
  · obtain ⟨_,h⟩ := h
    dsimp at h
    split at h <;> rw [←h.2.2.2]
    · exact ((Span.advance.trans .advance).trans .advance).trans .advance
    · exact (Span.advance.trans .advance).trans .advance
  · rw [←h.2]; exact .refl

def Implied (defaults : PlaceTypes) (s : Cursor) (declared final : List Parameter) :=
  if declared.isEmpty ∧ (token s).text = "=>" then
    [{name := anonymousResult, ty := (defaults.lookup anonymousResult).getD ""}] = final
  else declared = final

theorem inferred_iff : Reads (inferredResult defaults outs) s ps t ↔ Implied defaults s outs ps ∧ s = t := by
  cases outs with
  | nil =>
    by_cases inline_ : (token s).text = "=>" <;> simp [inferredResult,Implied,inline_,and_assoc,exists_and_left]
  | cons _ _ => simp [inferredResult,Implied]

def Declared (defaults : PlaceTypes) (s : Cursor) (p : Ports) (t : Cursor) :=
  ∃ u, Groups [")"] .inputs defaults s p.declared u ∧ ((token u).text = ")" ∧ (token u).lexical) ∧
    ∃ outs v, Results ⟨defaults,p.known⟩ (advance u) outs v ∧
      ∃ w, Failure ⟨defaults,p.known⟩ outs v p.failure w ∧
        Authority w p.spawn? t ∧ Implied defaults t outs p.outputs

theorem declared_iff : Reads (readPorts defaults) s ports t ↔ Declared defaults s ports t := by
  obtain ⟨args,outs,errs,a,index,rfl⟩ := ports
  simp [readPorts,Vive.Surface.Frame.Logical.readExits,Declared,parameters_iff,results_iff,failure_iff,
    authority_iff,inferred_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,u,ps,cl,written,raw,v,success,_,w,failure,_,_,auth,_,result,rfl,rfl,rfl,rfl,rfl,_⟩
    exact ⟨u,ps,cl,written,raw,v,success,w,failure,auth,result⟩
  · rintro ⟨u,ps,cl,written,raw,v,success,w,failure,auth,result⟩
    exact ⟨_,u,ps,cl,written,raw,v,success,_,w,failure,_,_,auth,_,result,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Declared.span (h : Declared defaults s p t) : Span s t := by
  obtain ⟨_,args,_,_,_,success,_,failure,authority,_⟩ := h
  exact (((args.span.trans .advance).trans success.span).trans failure.span).trans authority.span

theorem Declared.valid (h : Declared defaults s p t) :
    (∀ x ∈ p.declared, RoleName x.name ∧ permitted .inputs x.mode) ∧
    (∀ x ∈ p.outputs, (RoleName x.name ∨ x.name = anonymousResult) ∧ x.mode = "") ∧
    (∀ x ∈ p.failure, RoleName x.1) := by
  obtain ⟨_,args,_,_,_,success,_,failure,_,inferred⟩ := h
  refine ⟨args.valid,?_,failure.valid⟩
  unfold Implied at inferred
  split at inferred
  · rw [←inferred]; simp
  · rw [←inferred]; exact success.valid

end ViveProofs.Parser.Headers
