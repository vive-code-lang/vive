-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Collection
import ViveProofs.Parser.Family.Checked
import ViveProofs.Parser.Family.Directive.Copied
import ViveProofs.Text.Prefix

/-! The record behind a published definition. Keep its located
    name and parameters, full template interval, and lexical mode.
    Project the declaration family from that authored record. -/
namespace ViveProofs.Parser.Family
open Vive.Source (WordArithmetic)
open Vive.Surface (Token)
open Vive.Surface.Frame (FamilyBody DeclarationFamily)
open Vive.Surface.Frame.Collection (State misplaced)
open Declared (Document Signature)

namespace Collection

structure Entry where
  index : Nat
  name : Token
  parameters : Array String
  body : FamilyBody
  statements : Bool
  arithmetic : WordArithmetic

def Entry.family (e : Entry) (path : String) : DeclarationFamily :=
  ⟨e.parameters,e.body.rows,path,e.index+2,e.body.indent,e.statements,e.arithmetic⟩

def Forbidden (statements : Bool) (raw : List Char) :=
  (∃ tag ∈ ["import","family","fragment","instantiate"], Directive.Starts raw tag) ∨
    (statements = false ∧ Directive.Selection raw [])

theorem misplaced_iff : misplaced kind line ↔ Forbidden kind line.toList := by
  simp only [misplaced,Forbidden,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Directive.starts_row,Directive.selection_row]

def Clean (kind : Bool) (b : FamilyBody) := ∀ row ∈ b.rows, ¬Forbidden kind (row.toList.drop b.indent)

theorem clean_iff {b : FamilyBody} : b.rows.findIdx? (fun r => misplaced kind (r.drop b.indent)) = none ↔ Clean kind b := by
  have cut (r : String) : (r.drop b.indent).toList = r.toList.drop b.indent := Text.drop_eq ..
  simp only [Clean,Array.findIdx?_eq_none_iff,Bool.eq_false_iff,ne_eq,misplaced_iff,cut]

structure Definition (path : String) (lines : Array String) (e : Entry) : Prop where
  live : e.index < lines.size
  header : Document (Signature e.statements) path lines[e.index]! (e.index+1) (e.name,e.parameters)
  body : Body lines (e.index+1) e.body
  allowed : Clean e.statements e.body

theorem Definition.distinct (h : Definition path lines e) : e.parameters.toList.Nodup := h.header.distinct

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
