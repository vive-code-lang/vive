-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Frames

/-! The logical header reader before qualifier, provider and direct
    signature normalization. A procedure can name states or list its exit masks.
    Every result contains a procedure with the declared name and hint. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Token Cursor)
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Header access parseHeader)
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

def masks (kind : Token) (s : Cursor) :=
  kind.text != "fn" && Vive.Surface.Frame.Logical.hasMasks s.tokens s.pos

def layout (kind : Token) (s : Cursor) := masks kind s || (token s 1).text == "%"

inductive Body (kind : Token) (file : Option String) (defaults : PlaceTypes) (site : Token) (vis : List String) (name : String)
    (cold : Bool) (s : Cursor) : Header → Cursor → Prop
  | physical (kw : layout kind s) (style : Kind kind true)
      (states : Physical file site vis name cold (masks kind s) s h t) :
      Body kind file defaults site vis name cold s h t
  | places (no : ¬layout kind s) (open_ : (token s).text = "(")
      (slots : Individual kind file site vis name cold defaults (advance s) h t) :
      Body kind file defaults site vis name cold s h t

theorem Body.span (h : Body kind file defaults site vis name cold s val t) : Span s t := by
  cases h with
  | physical _ _ read => exact read.span
  | places _ _ read => exact Span.advance.trans read.span

inductive Procedure (exported : Bool) (file : Option String) (defaults : PlaceTypes) (s : Cursor) : Header → Cursor → Prop
  | proc (mark : Access exported s vis u) (name : NamedProcedure (advance u) n cold v)
      (body : Body (token u) file defaults (token s) vis n cold v h t) :
      Procedure exported file defaults s h t

theorem parseHeader_iff : Reads (parseHeader file defaults exported) s h t ↔ Procedure exported file defaults s h t := by
  simp only [parseHeader,reads_bind,reads_get,reads_peek,reads_peekAt,reads_take,reads_expect,Prod.exists,access_iff,kind_iff,
    procedure_segment_iff,reads_ite,pure_bind,bind_pure,physical_iff,individual_iff,
    beq_iff_eq,and_assoc,exists_and_left,exists_eq_left',exists_const]
  constructor
  · rintro ⟨_,_,mark,_,_,_,name,(⟨yes,style,states⟩ | ⟨no,open_,slots⟩)⟩
    · exact .proc mark name (.physical yes style states)
    · exact .proc mark name (.places no open_ slots)
  · rintro ⟨mark,name,body⟩
    refine ⟨_,_,mark,_,_,_,name,?_⟩
    cases body with
    | physical yes style states => exact .inl ⟨yes,style,states⟩
    | places no open_ slots => exact .inr ⟨no,open_,slots⟩

theorem Body.keyword (h : Body kind file defaults site vis name cold s val t) :
    kind.text ∈ ["fn","proc","signature"] := by
  have ok {b : Bool} (style : Kind kind b) : kind.text ∈ ["fn","proc","signature"] := by
    rcases style with main | sig
    · cases b <;> simp_all
    · simp [sig]
  cases h with
  | physical _ style _ => exact ok style
  | places _ _ slots => cases slots with | declared _ style => exact ok style

theorem Procedure.span (h : Procedure exported file defaults s val t) : Span s t := by
  cases h with | proc vis name body => exact ((vis.span.trans .advance).trans name.span).trans body.span

theorem Body.procedure (h : Body kind file defaults site vis name cold s val t) :
    ∃ frame, val.declaration.procedure = some ⟨name,frame,cold⟩ ∧ val.declaration.header.file = file ∧
      val.declaration.header.number = site.line ∧ val.declaration.header.column = site.column := by
  cases h with
  | physical _ _ head => cases head; exact ⟨_,rfl,rfl,rfl,rfl⟩
  | places _ _ head => cases head; exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem Procedure.procedure (h : Procedure exported file defaults s val t) :
    ∃ q, val.declaration.procedure = some q ∧ val.declaration.header.file = file ∧
      val.declaration.header.number = (token s).line ∧ val.declaration.header.column = (token s).column := by
  cases h with
  | proc _ _ read =>
    obtain ⟨_,spec⟩ := read.procedure
    exact ⟨_,spec⟩

theorem Procedure.contract (h : Procedure exported file defaults s val t) :
    ∃ q, val.declaration.procedure = some q ∧
      ((val.inputs = [] ∧ val.outputs = [] ∧ val.failure = [] ∧ val.expression = #[]) ∨
        ∃ ps u v, Declared defaults u ps v ∧ Legal (ps.schema defaults) ∧
          val.inputs = (ps.schema defaults).inputs ∧ val.outputs = ps.outputs ∧ val.failure = ps.failure.map Prod.fst ∧
          q.frame.logical = some (Headers.contract ps)) := by
  obtain ⟨_,_,read⟩ := h
  cases read with
  | physical _ _ head =>
    cases head
    exact ⟨_,rfl,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  | places _ _ head =>
    cases head with
    | declared ps _ legal _ _ =>
      exact ⟨_,rfl,.inr ⟨_,_,_,ps,legal,rfl,rfl,rfl,logical_contract _ _ _⟩⟩

end ViveProofs.Parser.Headers
