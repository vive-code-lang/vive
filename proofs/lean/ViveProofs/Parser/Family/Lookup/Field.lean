-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Lookup
import ViveProofs.CodeColumns.Layout
import ViveProofs.Codes.Lookup.Labels
import ViveProofs.Text.Split

/-! The selected column of a lookup is the first matching byte
    field in the original schema. Its name is named to the group
    in the elaborated layout. -/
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
  col.name == fam ++ "_" ++ field && (col.encoding matches .bytes)

private theorem spelled_bytes : typeName enc = "bytes" ↔ enc = .bytes := by
  cases enc with
  | bytes => simp [typeName]
  | unsigned w => cases w <;> simp [typeName,CodeColumns.suffix]
  | floating p => cases p <;> simp [typeName,CodeColumns.suffix]

private theorem delimiter {xs a ys b : List Char} (l : ':' ∉ a) (r : ':' ∉ b)
    (same : xs ++ ':' :: a = ys ++ ':' :: b) : xs = ys ∧ a = b := by
  have unique (src ty : List Char) (no : ':' ∉ ty) :
      ((src ++ ':' :: ty).reverse.takeWhile (· != ':')) = ty.reverse := by
    have clean : ∀ c ∈ ty.reverse, c != ':' := fun c hit =>
      bne_iff_ne.mpr fun eq => no (eq ▸ List.mem_reverse.mp hit)
    rw [List.reverse_append,List.reverse_cons,List.append_assoc,List.takeWhile_append_of_pos clean]
    simp
  have cut := congrArg (fun cs : List Char => cs.reverse.takeWhile (· != ':')) same
  dsimp only at cut
  rw [unique xs a l,unique ys b r] at cut
  have : a = b := List.reverse_inj.mp cut
  subst b
  exact ⟨List.append_left_inj _ |>.mp same,rfl⟩

private theorem matches_iff (h : Field fam raw col) :
    matchColumn fam field col ↔ raw = field ++ ":bytes" := by
  obtain ⟨k,split,_,key⟩ := h
  obtain ⟨text,_,clean⟩ := (Text.splitOn_two raw ':').mp split
  have named : col.name = fam ++ "_" ++ field ↔ k = field := by
    rw [key]
    change String.mk (_ ++ k.toList) = String.mk (_ ++ field.toList) ↔ _
    cases k; cases field; simp
  have select : matchColumn fam field col ↔ k = field ∧ typeName col.encoding = "bytes" := by
    rw [spelled_bytes]
    unfold matchColumn
    rw [Bool.and_eq_true,beq_iff_eq,named]
    cases col.encoding <;> simp
  rw [select]
  constructor
  · rintro ⟨rfl,ty⟩; rw [ty] at text; exact congrArg String.mk text
  · intro eq
    have join : k.toList ++ ':' :: (typeName col.encoding).toList = field.toList ++ ':' :: "bytes".toList :=
      text.symm.trans (congrArg String.toList eq)
    obtain ⟨a,b⟩ := delimiter clean (by decide) join
    exact ⟨congrArg String.mk a,congrArg String.mk b⟩

private theorem pos_eq (h : Shape fam fs cs) :
    cs.findIdx? (matchColumn fam field) = fs.findIdx? (· == field ++ ":bytes") := by
  induction h with
  | nil => rfl
  | field valid more ih => simp [matches_iff valid,ih]

def Layout (d : Source.Declaration) :=
  ∃ fs cs, Schema d fs ∧ Shape d.header.words[1]! fs cs ∧ (cs.map Column.name).Nodup

private theorem fields {cols : Array Column} (schema : Schema d fs) (shape : Shape d.header.words[1]! fs cols.toList) :
    cols.findIdx? (matchColumn d.header.words[1]! field) = some j ↔ ByteField d field j := by
  have lookup : cols.findIdx? (matchColumn d.header.words[1]! field) =
      fs.findIdx? (· == field ++ ":bytes") := by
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
    exact iff_of_false (by simp [Source.Line.problem]) (no j)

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
