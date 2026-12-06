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

structure Entry where
  index : Nat
  name : Token
  params : Array Vive.Surface.Frame.TemplateFormal
  body : FamilyBody
  statements : Bool
  arithmetic : ArithmeticMode
  locals? : Option (Array String)

def Entry.family (e : Entry) (path : String) : DeclarationFamily :=
  ⟨e.params,e.body.rows,path,e.index+2,e.body.indent,e.statements,e.arithmetic,e.body.literal,e.locals?⟩

def Forbidden (statements : Bool) (raw : List Char) :=
  (∃ tag ∈ ["import","family","fragment","instantiate"], Directive.Starts raw tag) ∨
    (statements = false ∧ Directive.Selection raw [])

theorem misplaced_iff : misplaced kind line ↔ Forbidden kind line.toList := by
  simp only [misplaced,Forbidden,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Directive.starts_row,Directive.selection_row]

def Allowed (kind : Bool) (indent : Nat) (codes : Bool) : List String → Prop
  | [] => True
  | s::rows =>
    let row := (s.drop indent).toSubstring
    ¬Forbidden kind (s.toList.drop indent) ∧ (Vive.Source.siblingDirective row → codes = true) ∧
    Allowed kind indent (Vive.Source.codeRegion codes row) rows

def Clean (kind : Bool) (b : FamilyBody) := Allowed kind b.indent false b.rows.toList

private theorem remaining (b : FamilyBody) (j : Nat) (codes : Bool) :
    misplacedAt? kind b j codes = none ↔ Allowed kind b.indent codes (b.rows.toList.drop j) := by
  rw [misplacedAt?]
  by_cases live : j < b.rows.size
  · rw [dif_pos live,List.drop_eq_getElem_cons (by simpa using live),Array.getElem_toList live,Allowed]
    have cut : (b.rows[j].drop b.indent).toList = b.rows[j].toList.drop b.indent := Text.drop_eq ..
    let row := b.rows[j].drop b.indent
    have ok := remaining (kind := kind) b (j+1) (Vive.Source.codeRegion codes row.toSubstring)
    dsimp only [row] at ok
    rw [←cut,←misplaced_iff,←ok]
    dsimp only
    cases misplaced kind (b.rows[j].drop b.indent) <;> cases codes <;>
      cases Vive.Source.siblingDirective (b.rows[j].drop b.indent).toSubstring <;> simp
  · rw [dif_neg live,List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt live)]
    simp [Allowed]
termination_by b.rows.size - j

theorem clean_iff {b : FamilyBody} : misplacedAt? kind b = none ↔ Clean kind b :=
  remaining b 0 false

theorem Clean.member (h : Clean kind b) (mem : row ∈ b.rows) : ¬Forbidden kind (row.toList.drop b.indent) := by
  have go {rows codes} (ok : Allowed kind b.indent codes rows) (here : row ∈ rows) :
      ¬Forbidden kind (row.toList.drop b.indent) := by
    induction rows generalizing codes with
    | nil => simp at here
    | cons _ rest ih =>
      rcases List.mem_cons.mp here with rfl | tail
      · exact ok.1
      · exact ih ok.2.2 tail
  exact go h (Array.mem_toList.mpr mem)

structure Definition (path : String) (lines : Array String) (e : Entry) : Prop where
  live : e.index < lines.size
  header : Document (Declared.Definition e.statements) path lines[e.index]! (e.index+1) (e.name,e.params,e.locals?)
  body : Body lines (e.index+1) e.body
  allowed : Clean e.statements e.body

theorem Definition.distinct (h : Definition path lines e) : (e.params.map (·.key)).toList.Nodup := by
  obtain ⟨_,_,_,⟨_,head,_⟩,_⟩ := h.header
  exact head.distinct

theorem Definition.extent (h : Definition path lines e) :
    e.index+1 < e.body.stop ∧ e.body.stop ≤ lines.size ∧ (e.family path).firstLine + (e.family path).body.size = e.body.stop+1 := by
  obtain ⟨_,gt,hi⟩ := h.body.bounds
  exact ⟨gt,hi,by dsimp [Entry.family]; have := h.body.size; omega⟩

structure Publishes (path : String) (lines : Array String) (statements : Bool) (s : State) (e : Entry) : Prop
    extends Definition path lines e where
  index : e.index = s.pos
  mode : e.arithmetic = s.arithmetic
  context : e.statements = statements
  fresh : s.families[e.name.text]? = none
  once : ¬(statements && (e.body.rows.filter Vive.Surface.Frame.Collection.bodyMarker).size > 1)

def Entry.insert (e : Entry) (path : String) (s : State) : State :=
  {s with pos:=e.body.stop,families:=s.families.insert e.name.text (e.family path)}

end Collection

end ViveProofs.Parser.Family
