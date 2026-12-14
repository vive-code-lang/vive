-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Correct
import ViveProofs.CodeColumns.Matrix
import ViveProofs.Grammar.ByteCells

namespace ViveProofs.Codes.Lookup

open Vive.Source (Declaration Line)
open Vive.Surface.Frame.CodeColumns (schema?)
open ViveProofs.CodeColumns (Schema schema_iff memberName)
open Grammar.ByteCells (Literal)

def ByteField (d : Declaration) (name : String) (j : Nat) :=
  let name := Vive.Source.memberName name
  ∃ layout, Schema d layout ∧ ∃ h : j < layout.length, layout[j] = name ++ ":bytes" ∧
    ∀ k (before : k < j), layout[k]'(Nat.lt_trans before h) ≠ name ++ ":bytes"

private def column? (d : Declaration) (name : String) :=
  (schema? d).bind (·.findIdx? (· == Vive.Source.memberName name ++ ":bytes"))

private theorem column_iff : column? d f = some index ↔ ByteField d f index := by
  simp [column?,ByteField,Option.bind_eq_some,List.findIdx?_eq_some_iff_getElem,schema_iff]

/-- The key of a member is the decoded byte literal in its own row at
    the position named by the chosen bytes column. -/
def Label (d : Declaration) (col name : String) (tag : Nat) (bs : List UInt8) :=
  ∃ j row raw, ByteField d col j ∧ d.body[tag+1]? = some row ∧ memberName row = name ∧
    row.words[j+1]? = some raw ∧ Literal raw bs

private def decoded (s : String) := (Vive.Surface.Frame.CodeColumns.readBytes s).toOption.map Array.toList

private theorem decoded_iff : decoded s = some bs ↔ Literal s bs := by
  constructor
  · intro h
    unfold decoded at h
    cases found : Vive.Surface.Frame.CodeColumns.readBytes s with
    | error e => rw [found] at h; contradiction
    | ok arr =>
      rw [found] at h
      cases Option.some.inj h
      exact Grammar.ByteCells.decode_iff.mp found
  · intro h
    have ok := (Grammar.ByteCells.decode_iff (bytes := bs.toArray)).mpr h
    simp [decoded,ok,Except.toOption]

def keysFor (d : Declaration) (col : Option String) : Keys :=
  match col with
  | none => fun name _ => some (bytes name)
  | some f =>
    let pos := column? d f
    fun name tag => do
      let j ← pos
      let row ← d.body[tag+1]?
      if memberName row = name then decoded (← row.words[j+1]?) else none

theorem label_iff {tag : Nat} : keysFor d (some f) name tag = some bs ↔ Label d f name tag bs := by
  simp [keysFor,Label,Option.bind_eq_some,column_iff,decoded_iff]

end ViveProofs.Codes.Lookup
