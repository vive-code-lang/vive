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

open Vive.Surface.Frame.FragmentLocals
  (resolve infer targets declared logicalRows privateKey)

/-- A discard never introduces a whole name. Only a generated
    name such as `_{i}` can declare that prefix. -/
theorem discard_prefix (row : Array Token) :
    "_" ∈ (targets row).1 ↔ "_" ∈ (targets row).2 := by
  unfold targets
  dsimp only
  apply Array.foldl_induction (fun _ (p : Array String × Array String) => "_" ∈ p.1 ↔ "_" ∈ p.2)
  · simp
  · rintro i ⟨names,prefixes⟩ prev
    dsimp only at *
    split
    · simp [prev]
    · split <;> simp_all
      rename_i ne
      exact fun eq => (ne eq.symm).elim

/-- Private names exclude the reserved parameters and explicit locals. -/
theorem inferred_iff (seen : Std.HashSet String) :
    k ∈ infer seen names ↔ k ∈ names ∧ privateKey k ∧ k ∉ seen := by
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
    let names := (ps.map (·.key)).toList ++ (written.getD #[]).toList
    k ∈ (resolve true false ps rows written).keys ↔
      k ∈ written.getD #[] ∨
      (∃ row ∈ logicalRows rows, k ∈ (targets row).1) ∧ privateKey k ∧
        k ∉ names := by
  simp [resolve,Array.flatMap_map,declared,inferred_iff,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]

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
  headerText : String

def Entry.family (e : Entry) (path : String) : DeclarationFamily :=
  { headerText := e.headerText, parameters := e.params, body := e.body.rows, file := path, firstLine := e.body.first+1,
    sourceSite? := if e.body.first == e.index+1 then none else some (path,e.index+1,1),
    indent := e.body.indent, statements := e.statements, arithmetic := e.arithmetic,
    locals := resolve e.statements e.assembly e.params e.body.rows e.locals?,
    assembly := e.assembly, exported := e.exported, roles := e.roles,
    operandData := ⟨.pure (Vive.Surface.Frame.operandRoles e.params (logicalRows e.body.rows)),rfl⟩ }

theorem Entry.site (e : Entry) (path : String) : (e.family path).declarationSite = (path,e.index+1,1) := by
  by_cases same : e.body.first = e.index+1 <;> simp [DeclarationFamily.declarationSite,Entry.family,same]

def Forbidden (raw : List Char) :=
  (Directive.Starts raw "import" ∨ Directive.Definition raw [] ∨ Directive.Applies raw [] ∨
    Vive.Source.fileGroupDirective (String.mk raw).toSubstring) ∧
    ¬∃ word, Directive.WordAt raw (Text.width raw) 1 word ∧ word ∈ ["=",":=",":"]

theorem misplaced_iff : misplaced line ↔ Forbidden line.toList := by
  have second (word : String) :
      Vive.Surface.Frame.FamilyDirective.nextWord line line.utf8ByteSize 0 1 = .ok (some word) ↔
      Directive.WordAt line.toList (Text.width line.toList) 1 word := by
    simpa using Directive.next_iff (word:=word) (Text.Suffix.start line) (Text.width line.toList) 1
  simp only [misplaced,Forbidden,Bool.and_eq_true,Bool.or_eq_true,Directive.starts_row,Directive.defines_row,
    Directive.Defines,Directive.applies_row,or_assoc,←second]
  cases Vive.Surface.Frame.FamilyDirective.nextWord line line.utf8ByteSize 0 1 with
  | error _ => simp [Except.toOption]
  | ok maybe => cases maybe <;> simp [Except.toOption,Vive.Surface.Frame.Logical.Layout.Line.destination,or_assoc,and_assoc]

def Clean (b : FamilyBody) (asm : Bool) :=
  ∀ i (live : i < b.rows.size), (Body.state b.rows 0 asm i).depth = 0 →
    ¬Forbidden (b.rows[i].toList.drop b.indent)

theorem clean_iff {b : FamilyBody} : misplacedAt? b asm = none ↔ Clean b asm := by
  have cut (row : String) : (row.drop b.indent).toList = row.toList.drop b.indent := Text.drop_eq ..
  simp only [misplacedAt?,Body.first_none,Body.RowAt,Clean,Bool.or_eq_true,not_and,not_or,misplaced_iff,cut]

theorem validate_iff : Vive.Surface.Frame.Collection.validate path b asm = .ok () ↔ Clean b asm := by
  rw [←clean_iff]
  unfold Vive.Surface.Frame.Collection.validate
  cases misplacedAt? b asm <;> simp [Vive.Surface.failAt,pure,Except.pure]

def pasted (t : Token) : Bool :=
  (!t.lexical || t.text.contains '{') && !Vive.Core.ByteLiterals.quoted t.text &&
    (!Vive.Surface.Frame.Family.inBraces t.text || (Vive.Surface.Frame.Family.unbraced t.text).contains '{')

/-- Escaped pieces can join an interpolation in a template. -/
def headerParts (ts : Array Vive.Surface.Token) :=
  Vive.Surface.Frame.rowTemplate (ts.map fun t => if t.text.front == '`' then {t with role := .composed []} else t)

/-- Every public input names a whole operand. -/
def DirectNames (src : Vive.Surface.Frame.TemplateSource) (line : Nat) : Prop :=
  src.exported && (src.headerText.contains '{' || src.headerText.contains '`') →
    ∃ ts, Vive.Surface.lex src.file src.headerText line = .ok ts ∧
      ∀ t ∈ headerParts ts, ¬pasted t

structure Definition (path : String) (lines : Array String) (e : Entry) : Prop where
  live : e.index < lines.size
  staged : e.assembly ↔ Directive.Assembly lines[e.index]!.toList []
  exported : e.exported ↔ Directive.Starts lines[e.index]!.toList "pub"
  header : Document (Declared.Definition e.statements e.assembly e.exported) path (FamilyBody.group lines e.index).2 (e.index+1) (e.name,e.params,e.locals?)
  body : Body lines (FamilyBody.group lines e.index).1 e.body (Vive.Surface.Frame.FamilyDirective.assembly lines[e.index]!.toSubstring)
  direct : DirectNames (e.family path).toTemplateSource e.name.line
  defaults : Vive.Surface.Frame.Collection.publicInputIssue? e.exported e.params = none
  allowed : Clean e.body e.assembly
  lexical : (Vive.Surface.Frame.directiveRows (logicalRows e.body.rows)).findSome?
    (Vive.Surface.Frame.FragmentLocals.invalidHead? (e.params.map (Vive.Surface.Frame.Family.roleKey ·.key))) = none
  targets : (Vive.Surface.Frame.operandRoles e.params (logicalRows e.body.rows)).error? = none
  text : e.headerText = (FamilyBody.group lines e.index).2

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
