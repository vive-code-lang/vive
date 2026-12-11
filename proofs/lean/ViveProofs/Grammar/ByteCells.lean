-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns.Source
import ViveProofs.Grammar.ByteLiterals

namespace ViveProofs.Grammar.ByteCells

open Vive.Surface.Frame.CodeColumns (readBytes appendPart)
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

private theorem append_iff :
    appendPart start token = .ok data ↔
      ∃ bytes, ByteLiterals.Literal token bytes ∧ data = start ++ bytes.toArray := by
  cases decoded : Vive.Core.ByteLiterals.decode token with
  | error e =>
    simp only [appendPart,decoded,Except.mapError,bind,Except.bind]
    constructor
    · intro bad; contradiction
    · rintro ⟨xs,h,_⟩
      have found := (ByteLiterals.decode_iff (bytes := xs.toArray)).mpr h
      rw [decoded] at found; contradiction
  | ok xs =>
    simp only [appendPart,decoded,Except.mapError,bind,Except.bind,pure,Except.pure,Except.ok.injEq]
    constructor
    · intro eq; exact ⟨xs.toList,ByteLiterals.decode_iff.mp decoded,by simpa using eq.symm⟩
    · rintro ⟨ys,h,rfl⟩
      have found := (ByteLiterals.decode_iff (bytes := ys.toArray)).mpr h
      rw [decoded] at found
      rw [Except.ok.inj found]

private theorem collect (xs : List String) (start data : Array UInt8) :
    xs.foldlM appendPart start = .ok data ↔ Pieces xs start.toList data.toList := by
  induction xs generalizing start with
  | nil => simp [Pieces,pure,Except.pure]
  | cons token xs ih =>
    rw [List.foldlM_cons,Pieces]
    constructor
    · intro ok
      obtain ⟨next,one,more⟩ := bind_ok ok
      obtain ⟨vs,read,rfl⟩ := append_iff.mp one
      exact ⟨vs,read,by simpa using (ih _).mp more⟩
    · rintro ⟨vs,read,more⟩
      rw [append_iff.mpr ⟨vs,read,rfl⟩]
      simp only [bind,Except.bind,ih]
      simpa using more

theorem decode_iff : readBytes text = .ok bytes ↔ Literal text bytes.toList := by
  unfold readBytes Literal
  by_cases group : text.front = '('
  · by_cases closed : text.back = ')'
    · simp only [group,closed,beq_self_eq_true,↓reduceIte,true_and]
      let parts := Vive.Source.tokens ((text.drop 1).dropRight 1)
      change (if parts.isEmpty then throw "empty byte cell" else parts.foldlM appendPart #[]) = .ok _ ↔ parts ≠ [] ∧ Pieces parts [] _
      cases parts with
      | nil => simp
      | cons tok more => simpa using collect (tok :: more) #[] bytes
    · simp [group,closed,bind,Except.bind,throw,pure,Except.pure]
  · simpa [group] using (ByteLiterals.decode_iff (text := text) (bytes := bytes))

end ViveProofs.Grammar.ByteCells
