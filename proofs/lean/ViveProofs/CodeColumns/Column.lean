-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Schema

import ViveProofs.Text.StripPrefix

namespace ViveProofs.CodeColumns
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns
open Vive.Core.Result (bind_ok)

open Vive.Source (Declaration Line)
open Vive.Core.IR (WordWidth)

def suffix : WordWidth → String
  | .u8 => "8" | .u16 => "16" | .u32 => "32" | .u64 => "64"

def typeName : Encoding → String
  | .bytes => "bytes"
  | .unsigned w => "u" ++ suffix w
  | .floating .binary32 => "f32"
  | .floating .binary64 => "f64"

private theorem bits_iff : WordWidth.parseBits s = .ok w ↔ s = suffix w := by
  unfold WordWidth.parseBits
  split <;> cases w <;> simp_all [suffix,pure,Except.pure]

private def readUnsigned (site : Line) (ty : String) : Except String Encoding := do
  let some bits := ty.dropPrefix? "u" | site.problem "expected an unsigned width, f32, f64 or bytes"
  let w ← (WordWidth.parseBits bits.toString).mapError (site.location ++ ": " ++ ·)
  pure (.unsigned w)

private theorem unsigned_ok : readUnsigned site ty = .ok x ↔ ∃ w, ty = "u" ++ suffix w ∧ x = .unsigned w := by
  unfold readUnsigned
  simp only [←Text.dropPrefix_iff]
  cases ty.dropPrefix? "u" with
  | none => simp [Line.problem]
  | some bits =>
    simp only [Option.map,Option.some.injEq,←bits_iff]
    cases h : WordWidth.parseBits bits.toString <;> simp [h,pure,Except.pure,Except.mapError,bind,Except.bind,eq_comm]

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
  · change readUnsigned site ty = .ok value ↔ _
    simp_all [unsigned_ok]

def Field (family raw : String) (col : Column) : Prop :=
  ∃ k, raw.splitOn ":" = [k,typeName col.encoding] ∧ Grammar.Lexical.Name k ∧ col.name = family ++ "_" ++ k

theorem field_iff (family : String) (site : Line) (raw : String) :
    Column.read family site raw = .ok col ↔ Field family raw col := by
  rcases col with ⟨name,ty⟩
  unfold Field Column.read
  dsimp only
  split
  · rename_i key spelling shape
    by_cases valid : Vive.Identifier.valid key
    · simp only [valid,↓reduceIte,pure_bind]
      change (do
        let w ← Column.parseEncoding site spelling
        return (⟨family ++ "_" ++ key,w⟩ : Column)) = .ok _ ↔ _
      have keyOK := (Grammar.Lexical.name_iff key).mp valid
      simp only [shape,List.cons.injEq,and_true,← encoding_iff (site := site)]
      cases read : Column.parseEncoding site spelling <;>
        simp [read,keyOK,bind,Except.bind,pure,Except.pure,and_assoc]
      exact ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩
    · simp [shape,valid,Line.problem,bind,Except.bind,← Grammar.Lexical.name_iff,and_assoc]
  · rename_i invalid
    simp only [Line.problem]
    constructor
    · intro bad; contradiction
    · rintro ⟨_,e,_⟩
      exact (invalid _ _ e).elim

end ViveProofs.CodeColumns
