-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Schema

import ViveProofs.Text.Scan
import ViveProofs.Text.Prefix
import ViveProofs.Text.Qualified

namespace ViveProofs.CodeColumns
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns
open Vive.Source (Line)
open Vive.Core.IR (WordWidth)

def suffix : WordWidth → String
  | .u8 => "8" | .u16 => "16" | .u32 => "32" | .u64 => "64"

def typeName : Encoding → String
  | .bytes => "bytes"
  | .unsigned w => "u" ++ suffix w
  | .floating .binary32 => "f32"
  | .floating .binary64 => "f64"

private theorem unsigned_iff : WordWidth.ofName? s = some w ↔ s = "u" ++ suffix w := by
  constructor
  · unfold WordWidth.ofName?
    split <;> intro h <;> cases h <;> rfl
  · rintro rfl
    cases w <;> rfl

private theorem spells (x : Encoding) (s : String) : s = typeName x ↔
    (s = "bytes" ∧ x = .bytes) ∨ (s = "f32" ∧ x = .floating .binary32) ∨
      (s = "f64" ∧ x = .floating .binary64) ∨ ∃ w, s = "u" ++ suffix w ∧ x = .unsigned w := by
  cases x with
  | floating p => cases p <;> simp [typeName]
  | unsigned w => simp [typeName]
  | bytes => simp [typeName]

private theorem separate (w : WordWidth) : "bytes" ≠ "u" ++ suffix w ∧
    "f32" ≠ "u" ++ suffix w ∧ "f64" ≠ "u" ++ suffix w := by cases w <;> decide

private theorem encoding_iff : Column.parseEncoding site ty = .ok value ↔ ty = typeName value := by
  rw [spells]
  unfold Column.parseEncoding
  split
  · simp [separate,pure,Except.pure]; exact eq_comm
  · simp [separate,pure,Except.pure]; exact eq_comm
  · simp [separate,pure,Except.pure]; exact eq_comm
  · simp only [←unsigned_iff]
    cases h : WordWidth.ofName? ty <;> simp_all [invalidCodeRow,Vive.Surface.failAt]
    exact eq_comm

def Field (family raw : String) (col : Column)
    (stored : String → String := fun ty => (storage ty).1) : Prop :=
  ∃ k spelling, raw.splitOn ":" = [k,spelling] ∧ stored spelling = typeName col.encoding ∧
    Grammar.Lexical.Name k ∧ (col.name,col.field) = (family ++ "." ++ k,k)

theorem named_eq (site : Line) (raw : String) : namedField site raw =
    match raw.splitOn ":" with
    | [name,ty] => .ok (name,ty)
    | _ => invalidCodeRow site "expected a named code column" := by
  unfold namedField Vive.Source.slotField?
  rw [Text.field_eq,show String.singleton ':' = ":" from rfl]
  rcases raw.splitOn ":" with _ | ⟨a,_ | ⟨b,_ | ⟨c,xs⟩⟩⟩ <;> rfl

private theorem read_iff (family : String) (site : Line) (raw : String) (emptyType : stored "" = "") :
    Column.read family site raw stored = .ok col ↔ Field family raw col stored := by
  rcases col with ⟨owner,name,ty⟩
  unfold Field Column.read
  rw [named_eq]
  rcases raw.splitOn ":" with _ | ⟨key,_ | ⟨spelling,_ | ⟨c,xs⟩⟩⟩ <;>
    simp [invalidCodeRow,Vive.Surface.failAt,bind,Except.bind]
  have nonempty : typeName ty ≠ "" := by
    cases ty with
    | bytes => decide
    | floating p => cases p <;> decide
    | unsigned w => cases w <;> decide
  by_cases valid : Vive.Identifier.valid key
  · by_cases empty : spelling = ""
    · simp [valid,empty,emptyType,Ne.symm nonempty,invalidCodeRow,Vive.Surface.failAt,
        bind,Except.bind,pure,Except.pure]
    have keyOK := (Grammar.Lexical.name_iff key).mp valid
    simp only [← encoding_iff (site := site)]
    cases read : Column.parseEncoding site (stored spelling) <;>
      simp [read,valid,keyOK,empty,bind,Except.bind,pure,Except.pure,and_assoc]
    constructor <;> rintro ⟨rfl,rfl,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩
  · simp [valid,invalidCodeRow,Vive.Surface.failAt,bind,Except.bind,← Grammar.Lexical.name_iff]

theorem field_iff (family : String) (site : Line) (raw : String) :
    Column.read family site raw = .ok col ↔ Field family raw col :=
  read_iff family site raw (by
    simp [storage,Vive.Text.splitField?,(Text.first_none "" '<').mpr (by decide),WordWidth.storageName])

theorem numeric_field_iff (family : String) (site : Line) (raw : String) :
    Column.read family site raw WordWidth.storageName = .ok col ↔ Field family raw col WordWidth.storageName :=
  read_iff family site raw (by decide)

theorem bytes_storage : (storage ty).1 = "bytes" ↔ ty = "bytes" := by
  constructor
  · intro h
    unfold storage at h
    split at h
    · dsimp only at h
      split at h
      · rename_i yes
        dsimp only at h
        rw [h] at yes
        simp only [Bool.and_eq_true, Text.startsWith_iff] at yes
        obtain ⟨suffix,bad⟩ := yes.1.1
        cases bad
      · exact h
    · by_cases full : ty = "word" <;> simp_all [WordWidth.storageName]
  · rintro rfl
    simp [storage,Vive.Text.splitField?,(Text.first_none "bytes" '<').mpr (by decide),WordWidth.storageName]

private theorem spelled_bytes : typeName enc = "bytes" ↔ enc = .bytes := by
  cases enc with
  | bytes => simp [typeName]
  | unsigned w => cases w <;> simp [typeName,CodeColumns.suffix]
  | floating p => cases p <;> simp [typeName,CodeColumns.suffix]

theorem Field.bytes_iff (h : Field fam raw col) :
    (col.name = fam ++ "." ++ field ∧ col.encoding = .bytes) ↔ raw = field ++ ":bytes" := by
  obtain ⟨k,spelling,split,enc,_,key⟩ := h
  obtain ⟨text,_,clean⟩ := (Text.splitOn_two raw ':').mp split
  have named : col.name = fam ++ "." ++ field ↔ k = field := by
    rw [(Prod.mk.inj key).1]
    change String.mk (_ ++ k.toList) = String.mk (_ ++ field.toList) ↔ _
    cases k; cases field; simp
  rw [named, ←spelled_bytes, ←enc, bytes_storage]
  constructor
  · rintro ⟨rfl,ty⟩; rw [ty] at text; exact congrArg String.mk text
  · intro eq
    have join : k ++ String.singleton ':' ++ spelling = field ++ String.singleton ':' ++ "bytes" := by
      rw [String.append_assoc,String.append_assoc]
      exact congrArg String.mk (text.symm.trans (congrArg String.toList eq))
    have same := congrArg (fun s => Vive.splitAtLast? s ':') join
    dsimp only at same
    rw [Text.splitAtLast_join clean,Text.splitAtLast_join (show ':' ∉ "bytes".toList from by decide)] at same
    exact Prod.mk.inj (Option.some.inj same)

end ViveProofs.CodeColumns
