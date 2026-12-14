-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Lookup
import ViveProofs.CodeColumns.Layout
import ViveProofs.Codes.Lookup.Labels
import ViveProofs.Text.Split

/-! The selected column of a lookup is the first matching byte
    field in the original schema. Backticks protect a column
    from substitution and are removed before lookup. -/
namespace ViveProofs.Parser.Family
open Vive
open Vive.Surface.Frame.CodeLookup
open Vive.Core.Result (bind_ok)
open Grammar.Lexical (Name)
namespace Lookup
open Vive.Surface.Frame.CodeColumns (Column columns schema?)
open ViveProofs.CodeColumns (Field Shape Schema typeName)
open Codes.Lookup (ByteField)

private def matchColumn (fam field : String) (col : Column) :=
  col.name == fam ++ "." ++ Source.memberName field && (col.encoding matches .bytes)

private theorem matches_iff (h : Field fam raw col) :
    matchColumn fam field col ↔ raw = Source.memberName field ++ ":bytes" := by
  rw [← h.bytes_iff]
  unfold matchColumn
  rw [Bool.and_eq_true,beq_iff_eq]
  cases col.encoding <;> simp

private theorem pos_eq (h : Shape fam fs cs) :
    cs.findIdx? (matchColumn fam field) = fs.findIdx? (· == Source.memberName field ++ ":bytes") := by
  induction h with
  | nil => rfl
  | field valid more ih => simp [matches_iff valid,ih]

def Layout (d : Source.Declaration) :=
  ∃ fs cs, Schema d fs ∧ Shape d.header.words[1]! fs cs ∧ (cs.map Column.name).Nodup

private theorem fields {cols : Array Column} (schema : Schema d fs) (shape : Shape d.header.words[1]! fs cols.toList) :
    cols.findIdx? (matchColumn d.header.words[1]! field) = some j ↔ ByteField d field j := by
  have lookup : cols.findIdx? (matchColumn d.header.words[1]! field) =
      fs.findIdx? (· == Source.memberName field ++ ":bytes") := by
    cases cols
    simpa using pos_eq (field:=field) shape
  rw [lookup]
  simp [ByteField,←CodeColumns.schema_iff,(CodeColumns.schema_iff d).mpr schema,List.findIdx?_eq_some_iff_getElem]

private theorem find_iff (read : columns d id = .ok cols) :
    column d field = .ok j ↔ cols.findIdx? (matchColumn d.header.words[1]! field) = some j := by
  unfold column
  rw [read]
  simp only [bind,Except.bind]
  split
  · rename_i i eq
    change cols.findIdx? (matchColumn d.header.words[1]! field) = some i at eq
    rw [eq]
    simp [pure,Except.pure]
  · rename_i no
    exact iff_of_false (by simp [Vive.Surface.Frame.invalidCodeRow,Vive.Surface.failAt]) (no j)

theorem column_iff : column d field = .ok j ↔ Layout d ∧ ByteField d field j := by
  constructor
  · intro h
    obtain ⟨cols,read,_⟩ := bind_ok h
    have lookup := (find_iff read).mp h
    cases schema : schema? d with
    | none =>
      have : cols = #[] := by simpa [columns,schema,pure,Except.pure,eq_comm] using read
      simp [this] at lookup
    | some fs =>
      have s := (CodeColumns.schema_iff d).mp schema
      obtain ⟨shape,nodup⟩ := (CodeColumns.columns_iff s).mp read
      exact ⟨⟨fs,cols.toList,s,shape,nodup⟩,(fields s shape).mp lookup⟩
  · rintro ⟨⟨fs,cs,s,p,n⟩,index⟩
    have read : columns d id = .ok cs.toArray := (CodeColumns.columns_iff s).mpr ⟨p,n⟩
    exact (find_iff read).mpr ((fields (cols:=cs.toArray) s p).mpr index)

end Lookup

end ViveProofs.Parser.Family
