-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Frames.Members
import ViveProofs.Parser.Operands.Reader

/-! An implementation names a protocol and receiver, with bindings on
    the following rows. A dynamic declaration emits an open descriptor. -/
namespace ViveProofs.Parser.Frames.Interfaces
open Vive.Surface (Parse Cursor Token)
open Vive.Surface.Frame
open Vive.Source (Declaration Line)
open Operands (TypeOperand)
open Interface (declarationLine)

def Assignment (file : Option String) (s : Cursor) (value : Line) (t : Cursor) :=
  ∃ name v, Label s name v ∧ (token v).text = "=" ∧
    ∃ target, TypeOperand ["<line>"] (advance v) target t ∧ declarationLine file (token (advance v)) [name.text,target] = value

theorem assignment_iff : Reads (Interface.assignment file) s value t ↔ Assignment file s value t := by
  simp [Interface.assignment,Assignment,←label_iff,Operands.typeOperand_iff,and_assoc,exists_and_left]

theorem Assignment.span (h : Assignment file s x t) : Span s t := by
  obtain ⟨_,_,name,_,_,target,_⟩ := h
  exact (name.span.trans .advance).trans target.span

def TypeUse (params : List String) (stop : String) (contract : Bool) (s : Cursor) (ty : String) (t : Cursor) :=
  ∃ raw, TypeOperand [stop] s raw t ∧
    boundWord {s with typeName? := s.typeName?.map (Vive.Surface.TypeLookup.shadow (Vive.Surface.Frame.parameterSites s.tokens params))} t.pos raw contract = .ok ty

theorem typeUse_iff : Reads (Interface.typeUse params stop contract) s ty t ↔ TypeUse params stop contract s ty t := by
  simp [Interface.typeUse,TypeUse,Operands.typeOperand_iff,and_assoc,exists_and_left]

theorem TypeUse.span (h : TypeUse params stop contract s ty t) : Span s t :=
  let ⟨_,read,_⟩ := h; read.span

def Implementation (file : Option String) (s : Cursor) (decl : Declaration) (t : Cursor) :=
  ∃ params u, Parameters s params u ∧ ∃ spec v, TypeUse params "for" true u spec v ∧
    (token v).text = "for" ∧ ∃ ty w, TypeUse params "<line>" false (advance v) ty w ∧
    ∃ body, Group (Assignment file) w body t ∧
      {header := declarationLine file (token u) (["impl",TypeNames.expandNotation spec,TypeNames.expandNotation ty] ++ params),body} = decl

theorem implementation_iff : Reads (Interface.implementation file) s d t ↔ Implementation file s d t := by
  simp [Implementation,Interface.implementation,parameters_iff,typeUse_iff,
    rows_iff assignment_iff,and_assoc,exists_and_left]

theorem Implementation.span (h : Implementation file s d t) : Span s t := by
  obtain ⟨_,_,params,_,_,spec,_,_,_,ty,_,rows,_⟩ := h
  exact (((params.span.trans spec.span).trans .advance).trans ty.span).trans (rows.span (fun x => x.span))

def NamedDynamic (file : Option String) (vis : List String) (s : Cursor) (ds : Array Declaration) (t : Cursor) :=
  ∃ n u, Label s n u ∧ (token u).text = "=" ∧
    ∃ ty v, TypeUse [] "<line>" true (advance u) ty v ∧ (token v).text = "<line>" ∧
      (token (advance v)).text = "<eof>" ∧ #[Interface.descriptor file vis {(token (advance u)) with text := n.text} ty] = ds ∧ advance v = t

theorem namedDynamic_iff : Reads (Interface.namedDynamic file vis) s ds t ↔ NamedDynamic file vis s ds t := by
  simp [NamedDynamic,Interface.namedDynamic,←label_iff,typeUse_iff,reads_ite,and_assoc,exists_and_left]

theorem NamedDynamic.span (h : NamedDynamic file vis s ds t) : Span s t := by
  obtain ⟨_,_,n,_,_,_,ty,_,_,_,rfl⟩ := h
  exact ((n.span.trans .advance).trans ty.span).trans .advance

theorem NamedDynamic.emitted (h : NamedDynamic file vis s ds t) : ds.size = 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,_⟩ := h
  simp

def Dynamic (scope : HeaderScope) (file : Option String) (vis : List String) (s : Cursor) (ds : Array Declaration) (t : Cursor) :=
  if (token s 1).text ≠ "=" then
    let name := (token s).operandName.unquoted
    ∃ ms, Protocol {scope with defaults := {scope.defaults with inlineOpen := true}} file vis s ms t ∧
      ms.push (Interface.descriptor file vis name name.text) = ds
  else NamedDynamic file vis s ds t

theorem dynamic_iff : Reads (Interface.dynamic scope file vis) s ds t ↔ Dynamic scope file vis s ds t := by
  by_cases inline_ : (token s 1).text = "=" <;>
    simp [Dynamic,Interface.dynamic,inline_,namedDynamic_iff,protocol_iff,reads_ite,and_assoc,exists_and_left]

theorem Dynamic.span (h : Dynamic scope file vis s ds t) : Span s t := by
  unfold Dynamic at h
  split at h
  · obtain ⟨_,rows,_⟩ := h
    exact rows.span
  · exact h.span

theorem Dynamic.nonempty (h : Dynamic scope file vis s ds t) : ds ≠ #[] := by
  unfold Dynamic at h
  split at h
  · obtain ⟨ms,_,rfl⟩ := h
    intro eq
    have := congrArg Array.size eq
    simp at this
  · have := h.emitted
    rintro rfl
    simp at this

def marks (private_ : Bool) := if private_ then ["private"] else []

def Form (scope : HeaderScope) (file : Option String) (private_ : Bool) (s : Cursor) (ds : Array Declaration) (t : Cursor) :=
  match (token s).text with
  | "interface" => Protocol scope file (marks private_) (advance s) ds t
  | "impl" => private_ ∧ ∃ d, Implementation file (advance s) d t ∧ #[d] = ds
  | "dynamic" => Dynamic scope file (marks private_) (advance s) ds t
  | _ => False

theorem parse_iff : Reads (Interface.parse file private_ scope) s ds t ↔ Form scope file private_ s ds t := by
  simp [Interface.parse,and_assoc,exists_and_left]
  unfold Form
  cases private_ <;> simp only [marks,Bool.false_eq_true,↓reduceIte] <;>
    split <;> simp_all [protocol_iff,implementation_iff,dynamic_iff]

theorem Form.span (h : Form scope file private_ s ds t) : Span s t := by
  unfold Form at h
  split at h
  · exact Span.advance.trans h.span
  · obtain ⟨_,_,r,_⟩ := h
    exact Span.advance.trans r.span
  · exact Span.advance.trans h.span
  · contradiction

theorem Form.nonempty (h : Form scope file private_ s ds t) : ds ≠ #[] := by
  unfold Form at h
  split at h
  · exact h.nonempty
  · obtain ⟨_,_,_,rfl⟩ := h
    simp
  · exact h.nonempty
  · contradiction

end ViveProofs.Parser.Frames.Interfaces
