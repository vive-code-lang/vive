-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Schema

import ViveProofs.Text.Split
import ViveProofs.Text.Prefix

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

theorem split_role (ty : String) :
    (if ty.contains '<' then ty.splitOn "<" else [ty]) = ty.splitOn "<" := by
  split
  · rfl
  · rename_i plain
    exact ((Text.splitOn_one _ '<').mpr ⟨rfl,mt (Text.contains_iff ..).mpr plain⟩).symm

def Field (family raw : String) (col : Column)
    (stored : String → String := fun ty => (storage ty).1) : Prop :=
  ∃ k spelling, raw.splitOn ":" = [k,spelling] ∧ stored spelling = typeName col.encoding ∧
    Grammar.Lexical.Name k ∧ (col.name,col.field) = (family ++ "." ++ k,k)

private theorem read_iff (family : String) (site : Line) (raw : String) (emptyType : stored "" = "") :
    Column.read family site raw stored = .ok col ↔ Field family raw col stored := by
  rcases col with ⟨owner,name,ty⟩
  unfold Field Column.read
  dsimp only
  split
  · rename_i key spelling shape
    by_cases valid : Vive.Identifier.valid key
    · simp only [valid,↓reduceIte,pure_bind]
      by_cases empty : spelling == ""
      · have : spelling = "" := beq_iff_eq.mp empty
        subst spelling
        have no : stored "" ≠ typeName ty := by
          rw [emptyType]
          cases ty with
          | bytes => decide
          | floating p => cases p <;> decide
          | unsigned w => cases w <;> decide
        simp [shape,invalidCodeRow,Vive.Surface.failAt,empty,no,bind,Except.bind,and_assoc]
      simp only [empty,↓reduceIte,pure_bind]
      change (do
        let w ← Column.parseEncoding site (stored spelling)
        return (⟨family ++ "." ++ key,key,w⟩ : Column)) = .ok _ ↔ _
      have keyOK := (Grammar.Lexical.name_iff key).mp valid
      simp only [shape,List.cons.injEq,and_true,← encoding_iff (site := site)]
      cases read : Column.parseEncoding site (stored spelling) <;>
        simp [read,keyOK,bind,Except.bind,pure,Except.pure,and_assoc]
      exact ⟨fun h => ⟨h.2.2,h.1.symm,h.2.1.symm⟩,fun h => ⟨h.2.1.symm,h.2.2.symm,h.1⟩⟩
    · simp [shape,valid,invalidCodeRow,Vive.Surface.failAt,bind,Except.bind,← Grammar.Lexical.name_iff,and_assoc]
  · rename_i invalid
    simp only [invalidCodeRow,Vive.Surface.failAt]
    constructor
    · intro bad; contradiction
    · rintro ⟨_,_,e,_⟩
      exact (invalid _ _ e).elim

theorem field_iff (family : String) (site : Line) (raw : String) :
    Column.read family site raw = .ok col ↔ Field family raw col :=
  read_iff family site raw (by simp [storage,Text.contains_iff,WordWidth.storageName])

theorem numeric_field_iff (family : String) (site : Line) (raw : String) :
    Column.read family site raw WordWidth.storageName = .ok col ↔ Field family raw col WordWidth.storageName :=
  read_iff family site raw (by decide)

theorem bytes_storage : (storage ty).1 = "bytes" ↔ ty = "bytes" := by
  constructor
  · intro h
    simp only [storage,split_role] at h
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
    simp only [storage,split_role]
    split
    · rename_i w tail parts
      obtain ⟨eq,_,_⟩ := (Text.splitOn_two "bytes" '<').mp parts
      have : '<' ∈ "bytes".toList := by rw [eq]; simp
      contradiction
    · rfl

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
    have join : k.toList ++ ':' :: spelling.toList = field.toList ++ ':' :: "bytes".toList :=
      text.symm.trans (congrArg String.toList eq)
    obtain ⟨a,b⟩ := delimiter clean (by decide) join
    exact ⟨congrArg String.mk a,congrArg String.mk b⟩

end ViveProofs.CodeColumns
