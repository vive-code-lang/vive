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

def typeName : Option WordWidth → String
  | none => "bytes"
  | some width => "u" ++ suffix width

private theorem bits_iff : WordWidth.parseBits s = .ok w ↔ s = suffix w := by
  unfold WordWidth.parseBits
  split <;> cases w <;> simp_all [suffix,pure,Except.pure]

private theorem is_number (w : WordWidth) : typeName (some w) ≠ "bytes" := by
  cases w <;> decide

private theorem width_iff : Column.parseWidth site ty = .ok value ↔ ty = typeName value := by
  unfold Column.parseWidth
  by_cases bytes : ty = "bytes"
  · subst ty
    cases value with
    | none => simp [typeName,pure,Except.pure]
    | some w => simp [Ne.symm (is_number w),pure,Except.pure]
  · simp only [beq_iff_eq,if_neg bytes]
    cases value with
    | none =>
      simp only [typeName,bytes,iff_false]
      cases ty.dropPrefix? "u" with
      | none => simp [Line.problem]
      | some bits =>
        cases pass : WordWidth.parseBits bits.toString <;> simp [pass,Except.mapError,bind,Except.bind,pure,Except.pure]
    | some w =>
      change _ ↔ ty = "u" ++ suffix w
      rw [← Text.dropPrefix_iff]
      cases ty.dropPrefix? "u" with
      | none => simp [Line.problem]
      | some bits =>
        change _ ↔ some bits.toString = some (suffix w)
        rw [Option.some.injEq,← bits_iff]
        cases pass : WordWidth.parseBits bits.toString <;> simp [pass,Except.mapError,bind,Except.bind,pure,Except.pure]

def Field (family raw : String) (col : Column) : Prop :=
  ∃ k, raw.splitOn ":" = [k,typeName col.width] ∧ Grammar.Lexical.Name k ∧ col.name = family ++ "_" ++ k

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
        let w ← Column.parseWidth site spelling
        return (⟨family ++ "_" ++ key,w⟩ : Column)) = .ok _ ↔ _
      have keyOK := (Grammar.Lexical.name_iff key).mp valid
      simp only [shape,List.cons.injEq,and_true,← width_iff (site := site)]
      cases read : Column.parseWidth site spelling <;>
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
