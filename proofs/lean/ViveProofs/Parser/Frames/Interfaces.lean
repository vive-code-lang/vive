-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Frames.Members
import ViveProofs.Parser.Frames.Directives
import ViveProofs.Parser.Path

/-! Braced implementations lower to one row per assignment. A dynamic
    binding lowers to an open record for external receivers or to a
    variant and its ordered dispatch cases for internal receivers. -/
namespace ViveProofs.Parser.Frames.Interfaces
open Vive.Surface (Parse Cursor Token)
open Vive.Surface.Frame hiding name Declaration
open Vive.Source (Declaration Line)
open Declarations (name_iff names_iff Separated)
open Operands (Operand)
open Data (declarationLine)

inductive Parameters (s : Cursor) : List String → Cursor → Prop
  | absent (no : (token s).text ≠ "<") : Parameters s [] s
  | names (op : (token s).text = "<") (params : Separated Declarations.Name (advance s) xs u)
      (cl : (token u).text = ">") : Parameters s (xs.map (·.text)) (advance u)

theorem parameters_iff : Reads Interface.parameters s vals t ↔ Parameters s vals t := by
  simp [Interface.parameters,accept_bind,names_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨op,_,_,params,cl,rfl,rfl⟩)
    · exact .absent no
    · exact .names op params cl
  · intro h
    cases h with
    | absent no => exact .inl ⟨no,rfl,rfl⟩
    | @names xs u op params cl => exact .inr ⟨op,xs.toArray,u,params,cl,rfl,rfl⟩

theorem Parameters.span (h : Parameters s ns t) : Span s t := by
  cases h with
  | absent => exact .refl
  | names _ params => exact (Span.advance.trans (params.span (fun n => n.span))).trans .advance

def Kind (s : Cursor) (kind : String) (t : Cursor) :=
  if (token s).text = "type" then kind = "type" ∧ t = advance s else kind = "method" ∧ t = s

theorem Kind.span (h : Kind s k t) : Span s t := by
  unfold Kind at h
  split at h <;> rw [h.2]
  · exact .advance
  · exact .refl

def Assignment (file : Option String) (s : Cursor) (value : Line) (t : Cursor) :=
  ∃ k u, Kind s k u ∧ ∃ name v, Declarations.Name u name v ∧ (token v).text = "=" ∧
    ∃ target, Operand [";","}"] (advance v) target t ∧ declarationLine file name [k,name.text,target] = value

theorem assignment_iff : Reads (Interface.assignment file) s value t ↔ Assignment file s value t := by
  by_cases b : (token s).text = "type" <;>
    simp [b,Interface.assignment,Assignment,Kind,accept_bind,←name_iff,Operands.operand_iff,and_assoc,exists_and_left]

theorem Assignment.span (h : Assignment file s x t) : Span s t := by
  obtain ⟨_,_,kind,_,_,name,_,_,target,_⟩ := h
  exact ((kind.span.trans name.span).trans .advance).trans target.span

def Implementation (file : Option String) (s : Cursor) (decl : Declaration) (t : Cursor) :=
  ∃ params u, Parameters s params u ∧ ∃ n v, Path u n v ∧ (token v).text = "for" ∧
    ∃ ty w, Operand ["{"] (advance v) ty w ∧ ∃ body, Group false (Assignment file) w body t ∧
      {header := declarationLine file n (["impl",n.text,ty] ++ params),body} = decl

theorem implementation_iff : Reads (Interface.implementation file) s d t ↔ Implementation file s d t := by
  simp [Implementation,Interface.implementation,parameters_iff,reference_iff,Operands.operand_iff,
    braced_iff assignment_iff,and_assoc,exists_and_left]

theorem Implementation.span (h : Implementation file s d t) : Span s t := by
  obtain ⟨_,_,params,_,_,n,_,_,_,ty,_,rows,_⟩ := h
  exact (((params.span.trans n.span.1).trans .advance).trans ty.span).trans (rows.span (fun x => x.span))

def Alternative (file : Option String) (s : Cursor) (value : Line) (t : Cursor) :=
  ∃ n u, Declarations.Name s n u ∧ (token u).text = ":" ∧
    ∃ ty, Operand [",",";","}"] (advance u) ty t ∧ declarationLine file n [n.text,ty] = value

theorem alternative_iff : Reads (Interface.alternative file) s line t ↔ Alternative file s line t := by
  simp [Alternative,Interface.alternative,←name_iff,Operands.operand_iff,and_assoc,exists_and_left]

theorem Alternative.span (h : Alternative file s x t) : Span s t := by
  obtain ⟨_,_,n,_,_,ty,_⟩ := h
  exact (n.span.trans .advance).trans ty.span

def Cases (file : Option String) (s : Cursor) (rows : Array Line) (t : Cursor) :=
  Group true (Alternative file) s rows t ∨ ((token s).text = ";" ∧ rows = #[] ∧ advance s = t)

theorem cases_iff : Reads (Interface.alternatives file) s rows t ↔ Cases file s rows t := by
  simp [Interface.alternatives,Cases,accept_bind,braced_iff alternative_iff]
  by_cases end_ : (token s).text = ";" <;> simp [end_,Group,and_comm]

theorem Cases.span (h : Cases file s vals t) : Span s t := by
  rcases h with rows | ⟨_,_,rfl⟩
  · exact rows.span (fun x => x.span)
  · exact .advance

def NamedDynamic (file : Option String) (vis : List String) (s : Cursor) (ds : Array Declaration) (t : Cursor) :=
  ∃ n u, Declarations.Name s n u ∧ (token u).text = "=" ∧
    ∃ ty v, Operand ["{",";"] (advance u) ty v ∧ ∃ rows, Cases file v rows t ∧
      Interface.dynamicDeclarations file vis n ty rows = ds

theorem namedDynamic_iff : Reads (Interface.namedDynamic file vis) s ds t ↔ NamedDynamic file vis s ds t := by
  simp [NamedDynamic,Interface.namedDynamic,←name_iff,Operands.operand_iff,cases_iff,and_assoc,exists_and_left]

theorem NamedDynamic.span (h : NamedDynamic file vis s ds t) : Span s t := by
  obtain ⟨_,_,n,_,_,_,ty,_,rows,_⟩ := h
  exact ((n.span.trans .advance).trans ty.span).trans rows.span

theorem NamedDynamic.emitted (h : NamedDynamic file vis s ds t) : ds.size = 1 ∨ ds.size = 2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := h
  unfold Interface.dynamicDeclarations
  split <;> simp

def Dynamic (scope : HeaderScope) (file : Option String) (vis : List String) (s : Cursor) (ds : Array Declaration) (t : Cursor) :=
  if (token s 1).text ≠ "=" then
    ∃ ms, Protocol {scope with defaults := {scope.defaults with inlineOpen := true}} file vis s ms t ∧ ms ++ Interface.dynamicDeclarations file vis (token s) (token s).text #[] = ds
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
    simp [Interface.dynamicDeclarations] at this
  · have := h.emitted
    rintro rfl
    simp at this

def marks (private_ : Bool) := if private_ then ["private"] else []

def Form (scope : HeaderScope) (file : Option String) (private_ : Bool) (s : Cursor) (ds : Array Declaration) (t : Cursor) :=
  match (token s).text with
  | "interface" => Protocol scope file (marks private_) (advance s) ds t
  | "impl" => ∃ d, Implementation file (advance s) d t ∧ #[d] = ds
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
  · obtain ⟨_,r,_⟩ := h
    exact Span.advance.trans r.span
  · exact Span.advance.trans h.span
  · contradiction

theorem Form.nonempty (h : Form scope file private_ s ds t) : ds ≠ #[] := by
  unfold Form at h
  split at h
  · exact h.nonempty
  · obtain ⟨_,_,rfl⟩ := h
    simp
  · exact h.nonempty
  · contradiction

end ViveProofs.Parser.Frames.Interfaces
