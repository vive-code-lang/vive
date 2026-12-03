-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Instructions
import ViveProofs.Compiler.ByteLiterals.Native.Octal
import ViveProofs.Wire.Decimal

/-! A vv_bytes declaration contains a pointer to static octets and
    a size_t length. This grammar interprets the exact emitted C text
    given the destination spelling, up to the following statement. -/
namespace ViveProofs.Compiler.ByteLiterals.Native
open Vive.Core

open Vive.Core.Native (Emitter)

private def header (place : String) := ("  vv_bytes " ++ place ++ " = { (const uint8_t *)\"").toList
private def trailer (digits : List Char) := [',',' '] ++ digits ++ [' ','}',';']

/-- A declaration of the known destination. Its initializer contains
    one literal and its exact length in canonical decimal notation. -/
def Declaration (place : String) (characters : List Char) (bytes : List UInt8) (rest : List Char) :=
  ∃ body digits, characters = header place ++ body ∧ Wire.Numeral bytes.length digits ∧
    Body body bytes (trailer digits ++ rest)

private def strip (lead src : List Char) := if lead <+: src then some (src.drop lead.length) else none

private theorem strip_iff : strip lead src = some rest ↔ src = lead ++ rest := by
  unfold strip
  constructor
  · split
    · rename_i h
      obtain ⟨tail,rfl⟩ := h
      rw [List.drop_left]
      exact fun same => congrArg (lead ++ ·) (Option.some.inj same)
    · intro h; contradiction
  · rintro rfl
    rw [if_pos ⟨_,rfl⟩,List.drop_left]

private theorem digits_iff (n : Nat) : Wire.Numeral n chars ↔ chars = (toString n).toList :=
  (Wire.decimal_iff (.ofNat n) (String.mk chars)).trans String.ext_iff

/-- Reparse a single canonical declaration at the beginning of C
    source. The returned characters start just after the semicolon. -/
def readDeclaration (place : String) (src : List Char) : Option (List UInt8 × List Char) := do
  let body ← strip (header place) src
  let (bytes,after) ← readBody body
  let rest ← strip (trailer (toString bytes.length).toList) after
  return (bytes,rest)

theorem readDeclaration_iff :
    readDeclaration place chars = some (bytes,rest) ↔ Declaration place chars bytes rest := by
  unfold readDeclaration
  constructor
  · intro h
    obtain ⟨body,start,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨⟨payload,after⟩,raw,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨tail,number,h⟩ := Option.bind_eq_some.mp h
    cases Option.some.inj h
    rw [strip_iff] at start number
    rw [number] at raw
    exact ⟨body,_,start,(digits_iff _).mpr rfl,readBody_iff.mp raw⟩
  · rintro ⟨body,digits,eq,num,literal⟩
    rw [(digits_iff _).mp num] at literal
    have tail := strip_iff.mpr (show trailer (toString bytes.length).toList ++ rest = _ from rfl)
    simp only [strip_iff.mpr eq, readBody_iff.mpr literal, tail, Option.bind_eq_bind, Option.some_bind]
    rfl

private theorem chars_append (a b : String) : (a ++ b).toList = a.toList ++ b.toList := rfl

private theorem source (e : Emitter) (i : Nat) (b : ByteLiteral) :
    (e.byteLiteralDecl i b).toList =
      header (e.place i) ++ b.data.toList.flatMap escape ++ '"' :: trailer (toString b.data.size).toList := by
  change ("  vv_bytes " ++ e.place i ++ " = { (const uint8_t *)" ++
    ("\"" ++ String.mk (b.data.toList.flatMap escape) ++ "\"") ++ ", " ++ toString b.data.size ++ " };").toList = _
  simp only [header, trailer, chars_append, List.append_assoc]
  rfl

theorem emitted (e : Emitter) (i : Nat) (b : ByteLiteral) :
    Declaration (e.place i) ((e.byteLiteralDecl i b).toList ++ rest) b.data.toList rest := by
  rw [source]
  refine ⟨b.data.toList.flatMap escape ++ '"' :: (trailer (toString b.data.size).toList ++ rest),_,
    by simp [List.append_assoc],(digits_iff _).mpr rfl,written _⟩

theorem read_emitted (e : Emitter) (i : Nat) (b : ByteLiteral) :
    readDeclaration (e.place i) ((e.byteLiteralDecl i b).toList ++ rest) = some (b.data.toList,rest) :=
  readDeclaration_iff.mpr (emitted e i b)

/-- The generated declaration has only the intended byte contents
    and boundary, for every following source suffix. -/
theorem emitted_iff (e : Emitter) (i : Nat) (b : ByteLiteral) :
    Declaration (e.place i) ((e.byteLiteralDecl i b).toList ++ after) bytes rest ↔
      b.data.toList = bytes ∧ after = rest := by
  rw [←readDeclaration_iff,read_emitted,Option.some.injEq,Prod.mk.injEq]

end ViveProofs.Compiler.ByteLiterals.Native
