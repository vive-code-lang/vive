-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Frames
import ViveProofs.CoreSyntax.Types.Declaration

/-! The logical header reader before qualifier, provider and direct
    signature normalization. A procedure can name states or list its exit masks.
    Every result contains a procedure with the declared name and hint. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Token Cursor)
open Vive.Surface.Frame (PlaceTypes HeaderScope)
open Vive.Surface.Frame.Logical (Header access declaredParams headerBinders shadowTypes headerBody parseHeader)
open Operands (NamedProcedure procedure_segment_iff)

def Access (exported : Bool) (s : Cursor) (vis : List String) (t : Cursor) :=
  if exported && (token s).text == "policy" then ["policy"] = vis ∧ advance s = t
  else (if exported then [] else ["private"]) = vis ∧ s = t

theorem access_iff : Reads (access exported) s vis t ↔ Access exported s vis t := by
  cases exported <;> by_cases pol : (token s).text = "policy" <;>
    simp [access,Access,accept_bind,pol]

theorem Access.span (h : Access exported s vis t) : Span s t := by
  unfold Access at h
  split at h <;> rw [←h.2]
  · exact .advance
  · exact .refl

def inputEnd (kind : Token) (s : Cursor) :=
  if kind.text == "fn" then none else Vive.Surface.Frame.Logical.afterInputs? s.tokens s.pos

def masks (kind : Token) (s : Cursor) :=
  (inputEnd kind s).any fun i => s.tokens[i]?.any (·.text == "ok")

def layout (kind : Token) (s : Cursor) :=
  masks kind s || s.tokens.any (·.text == "%") (s.pos+1) ((inputEnd kind s).getD (s.pos+2))

inductive Body (kind : Token) (file : Option String) (defaults : PlaceTypes) (site : Token) (vis : List String) (name : String)
    (cold : Bool) (s : Cursor) : Header → Cursor → Prop
  | physical (kw : layout kind s) (style : Kind kind true)
      (states : Physical file site vis name cold (masks kind s) defaults s h t) :
      Body kind file defaults site vis name cold s h t
  | places (no : ¬layout kind s) (open_ : (token s).text = "(" ∧ (token s).lexical)
      (slots : Individual kind file site vis name cold defaults (advance s) h t) :
      Body kind file defaults site vis name cold s h t

theorem Body.span (h : Body kind file defaults site vis name cold s val t) : Span s t := by
  cases h with
  | physical _ _ read => exact read.span
  | places _ _ read => exact Span.advance.trans read.span

theorem headerBody_iff : Reads (headerBody file site vis n cold defaults kind) s h t ↔
    Body kind file defaults site vis n cold s h t := by
  simp only [headerBody,reads_bind,reads_get,reads_expectKeyword,kind_iff,reads_ite,pure_bind,bind_pure,
    physical_iff,individual_iff,and_assoc,exists_and_left,exists_eq_left',exists_const]
  constructor
  · rintro (⟨yes,style,states⟩ | ⟨no,open_,written,slots⟩)
    · exact .physical yes style states
    · exact .places no ⟨open_,written⟩ slots
  · intro body
    cases body with
    | physical yes style states => exact .inl ⟨yes,style,states⟩
    | places no open_ slots => exact .inr ⟨no,open_.1,open_.2,slots⟩

/-- A written binder has the distinct names and bounds of a Core declaration. -/
def GenericBinder (name : String) (params : List String) : Prop :=
  if name.contains '<' then ∃ d, CoreSyntax.Types.Declaration name d ∧ d.params = params else [] = params

theorem declaredParams_iff : declaredParams path site name = .ok params ↔ GenericBinder name params := by
  unfold declaredParams GenericBinder
  split
  · cases eq : Vive.Core.declaredProc name <;>
      simp [←CoreSyntax.Types.declaredProc_iff,eq,Vive.Surface.failAt]
  · simp

inductive Procedure (exported : Bool) (file : Option String) (scope : HeaderScope)
    (roles : PlaceTypes → PlaceTypes) (s : Cursor) : Header → Cursor → Prop
  | proc (mark : Access exported s vis u) (name : NamedProcedure (advance u) n cold v)
      (binder : GenericBinder n params)
      (body : Body (token u) file (roles (scope.defaults.bindParams params)) (token s) vis n cold
        {v with typeName? := shadowTypes (headerBinders v (token s).toSite params) v.typeName?,
                typeParams := (scope.defaults.bindParams params).parameters,
                signatureTypes? := Vive.Surface.Frame.Logical.bindSignature? v (scope.defaults.bindParams params)} h t) :
      Procedure exported file scope roles s
        {h with binders := headerBinders v (token s).toSite params,
                headers := {scope with defaults := scope.defaults.bindParams params}}
        {v with pos := t.pos}

theorem parseHeader_iff : Reads (parseHeader file scope roles exported) s h t ↔
    Procedure exported file scope roles s h t := by
  simp only [parseHeader,reads_bind,reads_get,reads_modify,reads_peek,reads_take,reads_pure,Prod.exists,access_iff,
    procedure_segment_iff,Frames.lift_iff,declaredParams_iff,headerBody_iff,and_assoc,exists_and_left,exists_eq_left',exists_const]
  constructor
  · rintro ⟨_,_,mark,_,_,_,name,_,binder,_,_,body,rfl,rfl⟩
    exact .proc mark name binder body
  · rintro ⟨mark,name,binder,body⟩
    exact ⟨_,_,mark,_,_,_,name,_,binder,_,_,body,rfl,rfl⟩

theorem Body.keyword (h : Body kind file defaults site vis name cold s val t) :
    kind.text ∈ ["fn","proc","signature"] := by
  have ok {b : Bool} (style : Kind kind b) : kind.text ∈ ["fn","proc","signature"] := by
    rcases style with main | sig
    · cases b <;> simp_all
    · simp [sig]
  cases h with
  | physical _ style _ => exact ok style
  | places _ _ slots => cases slots with | declared _ style => exact ok style

theorem Procedure.span (h : Procedure exported file scope roles s val t) : Span s t := by
  cases h with | proc vis name _ body => exact ((vis.span.trans .advance).trans name.span).trans ⟨rfl,body.span.forward⟩

theorem Body.procedure (h : Body kind file defaults site vis name cold s val t) :
    ∃ frame, val.declaration.procedure = some ⟨name,frame,cold⟩ ∧ val.declaration.header.file = file ∧
      val.declaration.header.number = site.line ∧ val.declaration.header.column = site.column := by
  cases h with
  | physical _ _ head => cases head; exact ⟨_,rfl,rfl,rfl,rfl⟩
  | places _ _ head => cases head; exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem Procedure.procedure (h : Procedure exported file scope roles s val t) :
    ∃ q, val.declaration.procedure = some q ∧ val.declaration.header.file = file ∧
      val.declaration.header.number = (token s).line ∧ val.declaration.header.column = (token s).column := by
  cases h with
  | proc _ _ _ read =>
    obtain ⟨_,spec⟩ := read.procedure
    exact ⟨_,spec⟩

private theorem binder_sites (span : Span s v) :
    headerBinders v site params = headerBinders s site params := by
  have eq := congrArg (fun c => headerBinders c site params) span.same
  exact eq

theorem Procedure.binders (h : Procedure exported file scope roles s val t) :
    ∃ params, GenericBinder val.declaration.procedure.get!.name params ∧
      val.headers = {scope with defaults := scope.defaults.bindParams params} ∧
      val.binders = headerBinders s (token s).toSite params := by
  cases h with
  | proc mark name binder body =>
    obtain ⟨_,yes,_⟩ := body.procedure
    simp only [yes]
    exact ⟨_,binder,rfl,binder_sites ((mark.span.trans .advance).trans name.span)⟩

theorem Procedure.contract (h : Procedure exported file scope roles s val t) :
    let defaults := roles val.headers.defaults
    ∃ q, val.declaration.procedure = some q ∧
      ((Frames.InputModes val.inputs ∧ val.outputs = [] ∧ val.failure = [] ∧ val.expression = #[]) ∨
        ∃ ps u v, Declared defaults u ps v ∧ Legal (ps.schema defaults) ∧
          val.inputs = (ps.schema defaults).inputs ∧ val.outputs = ps.outputs ∧ val.failure = ps.failure.map Prod.fst ∧
          q.frame.logical = some (Headers.contract ps)) := by
  obtain ⟨_,_,_,read⟩ := h
  cases read with
  | physical _ _ head =>
    obtain ⟨entry,_,_,_,_⟩ := head
    exact ⟨_,rfl,.inl ⟨entry.input_modes,rfl,rfl,rfl⟩⟩
  | places _ _ head =>
    cases head with
    | declared ps _ legal _ _ =>
      exact ⟨_,rfl,.inr ⟨_,_,_,ps,legal,rfl,rfl,rfl,logical_contract _ _ _⟩⟩

end ViveProofs.Parser.Headers
