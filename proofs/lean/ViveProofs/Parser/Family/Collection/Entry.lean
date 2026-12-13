-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Collection
import ViveProofs.Parser.Family.Checked
import ViveProofs.Parser.Family.Directive.Copied
import ViveProofs.Text.Prefix

/-! The record behind a published definition. Keep its located
    name and parameters, full template interval, and lexical mode.
    Project the declaration family from that authored record. -/
namespace ViveProofs.Parser.Family
open Vive.Source (ArithmeticMode)
open Vive.Surface (Token)
open Vive.Surface.Frame (FamilyBody DeclarationFamily)
open Vive.Surface.Frame.Collection (State misplaced misplacedAt?)
open Declared (Document)

namespace Collection

open Vive.Surface.Frame.FragmentLocals (resolve infer targets logicalRows)

/-- Selection keeps only plain, non-discarded names from the binding
    heads and excludes every reserved parameter and explicit local. -/
theorem inferred_iff (seen : Std.HashSet String) :
    k ∈ infer seen names ↔ k ∈ names ∧ Vive.Identifier.valid k ∧ k ≠ "_" ∧ k ∉ seen := by
  induction names generalizing seen with
  | nil => simp [infer]
  | cons n rest ih =>
    rw [infer]
    by_cases same : k = n
    · subst k
      split <;> simp_all [Std.HashSet.mem_iff_contains]
    · split <;> simp_all [Std.HashSet.mem_insert,Ne.symm same]

theorem inferred_distinct (seen : Std.HashSet String) (names : List String) :
    (infer seen names).Nodup := by
  induction names generalizing seen with
  | nil => simp [infer]
  | cons n rest ih =>
    rw [infer]
    split <;> simp [ih,inferred_iff,Std.HashSet.mem_insert]

theorem private_iff :
    k ∈ resolve true ps rows written ↔
      k ∈ written.getD #[] ∨
      (∃ row ∈ logicalRows rows, k ∈ targets row) ∧ Vive.Identifier.valid k ∧ k ≠ "_" ∧
        k ∉ (((ps.map (·.key)) ++ written.getD #[]).toList.map Vive.Surface.Frame.Family.unbraced) := by
  simp [resolve,inferred_iff,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]

structure Entry where
  index : Nat
  name : Token
  params : Array Vive.Surface.Frame.TemplateFormal
  body : FamilyBody
  statements : Bool
  arithmetic : ArithmeticMode
  locals? : Option (Array String)
  assembly : Bool
  exported : Bool
  roles : Vive.Surface.Frame.RoleDirectives

def Entry.family (e : Entry) (path : String) : DeclarationFamily :=
  { parameters := e.params, body := e.body.rows, file := path, firstLine := e.body.first+1,
    sourceSite? := if e.body.first == e.index+1 then none else some (path,e.index+1,1),
    indent := e.body.indent, statements := e.statements, arithmetic := e.arithmetic, literal := e.body.literal,
    locals := resolve (e.statements && !e.assembly) e.params e.body.rows e.locals?,
    assembly := e.assembly, exported := e.exported, roles := if e.statements then #[] else e.roles }

theorem Entry.site (e : Entry) (path : String) : (e.family path).declarationSite = (path,e.index+1,1) := by
  by_cases same : e.body.first = e.index+1 <;> simp [DeclarationFamily.declarationSite,Entry.family,same]

def Forbidden (raw : List Char) :=
  Directive.Starts raw "import" ∨ Directive.Definition raw [] ∨ Directive.Applies raw []

theorem misplaced_iff : misplaced line ↔ Forbidden line.toList := by
  simp only [misplaced,Forbidden,Bool.or_eq_true,Directive.starts_row,Directive.defines_row,Directive.Defines,Directive.applies_row,or_assoc]

def Allowed (indent : Nat) : List String → Prop
  | [] => True
  | s::rows =>
    let row := (s.drop indent).toSubstring
    ¬Forbidden (s.toList.drop indent) ∧ ¬Vive.Source.fileGroupDirective row ∧
    Allowed indent rows

def Clean (b : FamilyBody) := Allowed b.indent b.rows.toList

private theorem remaining (b : FamilyBody) (j : Nat) :
    misplacedAt? b j = none ↔ Allowed b.indent (b.rows.toList.drop j) := by
  rw [misplacedAt?]
  by_cases live : j < b.rows.size
  · rw [dif_pos live,List.drop_eq_getElem_cons (by simpa using live),Array.getElem_toList live,Allowed]
    have cut : (b.rows[j].drop b.indent).toList = b.rows[j].toList.drop b.indent := Text.drop_eq ..
    rw [←cut,←misplaced_iff,←remaining b (j+1)]
    dsimp only
    cases misplaced (b.rows[j].drop b.indent) <;>
      cases Vive.Source.fileGroupDirective (b.rows[j].drop b.indent).toSubstring <;> simp
  · rw [dif_neg live,List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt live)]
    simp [Allowed]
termination_by b.rows.size - j

theorem clean_iff {b : FamilyBody} : misplacedAt? b = none ↔ Clean b :=
  remaining b 0

theorem validate_iff : Vive.Surface.Frame.Collection.validate path b = .ok () ↔ Clean b := by
  rw [←clean_iff]
  unfold Vive.Surface.Frame.Collection.validate
  cases misplacedAt? b <;> simp [Vive.Surface.failAt,pure,Except.pure]

theorem Clean.member (h : Clean b) (mem : row ∈ b.rows) : ¬Forbidden (row.toList.drop b.indent) := by
  have go {rows} (ok : Allowed b.indent rows) (here : row ∈ rows) :
      ¬Forbidden (row.toList.drop b.indent) := by
    induction rows with
    | nil => simp at here
    | cons _ rest ih =>
      rcases List.mem_cons.mp here with rfl | tail
      · exact ok.1
      · exact ih ok.2.2 tail
  exact go h (Array.mem_toList.mpr mem)

structure Definition (path : String) (lines : Array String) (e : Entry) : Prop where
  live : e.index < lines.size
  staged : e.assembly ↔ Directive.Assembly lines[e.index]!.toList []
  exported : e.exported ↔ Directive.Starts lines[e.index]!.toList "pub"
  header : Document (Declared.Definition e.statements e.assembly e.exported) path (FamilyBody.group lines e.index).2 (e.index+1) (e.name,e.params,e.locals?)
  body : Body lines (FamilyBody.group lines e.index).1 e.body
  allowed : Clean e.body

theorem Definition.marker (h : Definition path lines e) :
    e.assembly = Vive.Surface.Frame.FamilyDirective.assembly lines[e.index]!.toSubstring :=
  Bool.eq_iff_iff.mpr (h.staged.trans (Directive.assembly_row _).symm)

theorem Definition.visibility (h : Definition path lines e) :
    e.exported = Vive.Surface.Frame.FamilyDirective.starts lines[e.index]!.toSubstring "pub" :=
  Bool.eq_iff_iff.mpr (h.exported.trans (Directive.starts_row _).symm)

theorem Definition.distinct (h : Definition path lines e) : (e.params.map (·.key)).toList.Nodup := by
  obtain ⟨_,_,_,⟨_,_,_,_,_,head,_⟩,_⟩ := h.header
  exact head.distinct

theorem Definition.extent (h : Definition path lines e) :
    e.index+1 < e.body.stop ∧ e.body.stop ≤ lines.size ∧ (e.family path).firstLine + (e.family path).body.size = e.body.stop+1 := by
  obtain ⟨at_,gt,hi⟩ := h.body.bounds
  have first := (FamilyBody.group_bounds h.live).1
  exact ⟨by omega,hi,by dsimp [Entry.family]; have := h.body.size; omega⟩

structure Publishes (path : String) (lines : Array String) (statements : Bool) (s : State) (e : Entry) : Prop
    extends Definition path lines e where
  index : e.index = s.pos
  mode : e.arithmetic = s.arithmetic
  roles : e.roles = s.roles
  context : e.statements = statements
  fresh : s.families[e.name.text]? = none
  once : ¬(statements && (e.body.rows.filter Vive.Surface.Frame.Collection.bodyMarker).size > 1)

def Entry.insert (e : Entry) (path : String) (s : State) : State :=
  {s with pos:=e.body.stop,families:=s.families.insert e.name.text (e.family path)}

end Collection

end ViveProofs.Parser.Family
