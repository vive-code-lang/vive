-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.CHeader.Source

namespace ViveProofs.Codes.CHeader

open Vive.Surface.Frame.CodeColumns (Column columns schema?)
open ViveProofs.CodeColumns (Field Shape typeName)

private theorem colAt {j : Nat} (s : Shape fam fs cs) (found : fs[j]? = some f) :
    ∃ c, cs[j]? = some c ∧ Field fam f c := by
  induction s generalizing j with
  | nil => contradiction
  | field read _ ih =>
    cases j with
    | zero => cases Option.some.inj found; exact ⟨_,rfl,read⟩
    | succ j => exact ih found

private theorem byteType {c : Column} (h : Field fam (f ++ ":bytes") c) : c.encoding = .bytes := by
  obtain ⟨name,split,_,_⟩ := h
  obtain ⟨spelling,_,_⟩ := (Text.splitOn_two (f ++ ":bytes") ':').mp split
  have last := congrArg List.getLast? spelling
  cases tag : c.encoding with
  | bytes => rfl
  | unsigned w =>
    cases w <;> simp [tag,typeName,CodeColumns.suffix] at last
  | floating p =>
    cases p <;> simp [tag,typeName] at last

private theorem column {j : Nat} (e : Expected cs d) (field : Lookup.ByteField d f j) :
    ∃ (cols : Array Column) (c : Column), e.layout = some cols ∧ cols.toList[j]? = some c ∧ c.encoding = .bytes := by
  obtain ⟨fs,schema,hi,spelling,_⟩ := field
  have sh := e.shape
  rw [layout?,(CodeColumns.schema_iff d).mpr schema] at sh
  cases read : columns d id with
  | error err => simp [read,Except.toOption] at sh
  | ok cols =>
    obtain ⟨shape,_⟩ := (CodeColumns.columns_iff schema).mp read
    have located : fs[j]? = some (f ++ ":bytes") := by rw [getElem?_pos fs j hi,spelling]
    obtain ⟨c,hit,ok⟩ := colAt shape located
    exact ⟨cols,c,by simpa [read,Except.toOption] using sh.symm,hit,byteType ok⟩

private theorem Rows.source (h : Rows cs d fields i xs rs) (seen : r ∈ rs) :
    ∃ j, FromRow cs d fields j r.entry r := by
  induction h with
  | done => contradiction
  | next row _ ih =>
    cases List.mem_cons.mp seen with
    | inl h =>
      subst r
      rw [←row.1] at row
      exact ⟨_,row⟩
    | inr h => exact ih h

theorem Expected.key {j : Nat} (e : Expected cs d) (field : Lookup.ByteField d f j) (seen : r ∈ e.rows) :
    ∃ bs, r.attrs[j]? = some (.bytes bs) ∧ Lookup.keysFor d (some f) r.name r.tag = some bs := by
  obtain ⟨cols,c,layout,selected,type_⟩ := column e field
  obtain ⟨i,_,source⟩ := e.values.source seen
  rw [layout] at source
  obtain ⟨line,hit,rfl,id,values⟩ := source
  obtain ⟨raw,_,token,cell,meaning⟩ := values.get selected
  rw [Attribute,type_] at meaning
  obtain ⟨bs,literal,rfl⟩ := meaning
  exact ⟨bs,cell,Lookup.label_iff.mpr ⟨j,line,raw,field,hit,id,by simpa using token,literal⟩⟩

theorem Expected.byte_iff {j : Nat} (e : Expected cs d) (field : Lookup.ByteField d f j) (seen : r ∈ e.rows) :
    Lookup.keysFor d (some f) r.name r.tag = some data ↔ r.attrs[j]? = some (.bytes data) := by
  obtain ⟨_,val,key⟩ := e.key field seen
  simp [val,key]

end ViveProofs.Codes.CHeader
