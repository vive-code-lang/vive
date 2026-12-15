-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns.Source
import ViveProofs.Grammar.ByteLiterals

namespace ViveProofs.Grammar.ByteCells

open Vive.Surface.Frame.CodeColumns (readBytes appendPart foldBytes)
open Vive.Core.Result (bind_ok)

/-- A group appends the literal bytes of each complete token in order. -/
def Pieces : List String → List UInt8 → List UInt8 → Prop
  | [], start, out => start = out
  | token::rest, start, out =>
    ∃ part, ByteLiterals.Literal token part ∧ Pieces rest (start ++ part) out

def Literal (text : String) (bytes : List UInt8) : Prop :=
  if text.front == '(' then
    let parts := Vive.Source.tokens ((text.drop 1).dropRight 1)
    text.back = ')' ∧ parts ≠ [] ∧ Pieces parts [] bytes
  else ByteLiterals.Literal text bytes

variable {emit : α → UInt8 → α}

private theorem append_iff :
    appendPart emit acc token = .ok data ↔
      ∃ bytes, ByteLiterals.Literal token bytes ∧ data = bytes.foldl emit acc := by
  unfold appendPart
  have valid := ByteLiterals.fold_iff (emit := emit) (text := token) (acc := acc) (out := data)
  cases e : Vive.Core.ByteLiterals.fold token emit acc <;> simpa [e,Except.mapError] using valid

private theorem collect (xs : List String) (start : List UInt8) :
    xs.foldlM (appendPart emit) (start.foldl emit acc) = .ok data ↔
      ∃ bs, Pieces xs start bs ∧ data = bs.foldl emit acc := by
  induction xs generalizing start with
  | nil => simp [Pieces,pure,Except.pure,eq_comm]
  | cons token xs ih =>
    rw [List.foldlM_cons]
    constructor
    · intro ok
      obtain ⟨next,one,more⟩ := bind_ok ok
      obtain ⟨vs,read,rfl⟩ := append_iff.mp one
      rw [←List.foldl_append,ih] at more
      obtain ⟨bs,tail,eq⟩ := more
      exact ⟨bs,⟨vs,read,tail⟩,eq⟩
    · rintro ⟨bs,⟨vs,read,tail⟩,eq⟩
      rw [append_iff.mpr ⟨vs,read,rfl⟩]
      simp only [bind,Except.bind,←List.foldl_append,ih]
      exact ⟨bs,tail,eq⟩

theorem fold_iff : foldBytes text emit acc = .ok out ↔
    ∃ bs, Literal text bs ∧ out = bs.foldl emit acc := by
  unfold foldBytes Literal
  by_cases group : text.front = '('
  · by_cases closed : text.back = ')'
    · simp [group,closed]
      generalize Vive.Source.tokens ((text.drop 1).dropRight 1) = parts
      cases parts with
      | nil => simp
      | cons tok more => simpa using collect (emit := emit) (acc := acc) (data := out) (tok :: more) []
    · simp [group,closed]
  · simpa [group] using (ByteLiterals.fold_iff (emit := emit) (acc := acc) (text := text) (out := out))

theorem decode_iff : readBytes text = .ok bytes ↔ Literal text bytes.toList := by
  rw [readBytes,fold_iff]
  cases bytes; simp

end ViveProofs.Grammar.ByteCells
