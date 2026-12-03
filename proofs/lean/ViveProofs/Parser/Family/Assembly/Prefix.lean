-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Assembly.Scan
import ViveProofs.Text.StripPrefix

/-! The '|>' marker is recognized after the initial whitespace.
    Its suffix is an exact byte-aligned window of the original row. -/
namespace ViveProofs.Parser.Family
open Text (Suffix width window)

namespace Assembly

def spaces (row : String) := row.toList.takeWhile Char.isWhitespace

def mark := ['|','>']

def Payload (row : String) (raw : List Char) := row.toList.dropWhile Char.isWhitespace = mark ++ raw

def PlainRow (row : String) := ∀ raw, ¬Payload row raw

def startAt (row : String) := width (spaces row) + width mark

theorem Payload.source (h : Payload row raw) : row.toList = (spaces row ++ mark) ++ raw := by
  rw [List.append_assoc,←h]
  exact (List.takeWhile_append_dropWhile ..).symm

theorem Payload.input (h : Payload row raw) : Suffix row (startAt row) raw :=
  ⟨spaces row ++ mark,congrArg String.mk h.source,(Text.width_append ..).symm⟩

private theorem all (row : String) : Suffix row 0 (row.toList ++ []) := by simpa using Suffix.start row

theorem trim (row : String) :
    row.toSubstring.trimLeft = window row (width (spaces row)) (row.toList.dropWhile Char.isWhitespace) := by
  have sub : window row 0 row.toList = row.toSubstring := by unfold window String.toSubstring; rw [Nat.zero_add]; rfl
  rw [←sub,(all row).trimLeft_window,Nat.zero_add]; rfl

theorem padding (row : String) : row.extract 0 row.toSubstring.trimLeft.startPos = String.mk (spaces row) := by
  rw [trim]
  have span : Suffix row 0 (spaces row ++ row.toList.dropWhile Char.isWhitespace) := by
    simp only [spaces,List.takeWhile_append_dropWhile]
    exact Suffix.start row
  have got := span.extract
  rw [Nat.zero_add] at got
  exact got

theorem payload_iff {row : String} : row.toSubstring.trimLeft.dropPrefix? "|>".toSubstring = some sub ↔
    ∃ raw, Payload row raw ∧ sub = window row (startAt row) raw := by
  have fields := (all row).afterWhile Char.isWhitespace
  rw [Nat.zero_add] at fields
  rw [trim]
  exact fields.dropPrefix_window "|>"

theorem plainRow_iff {row : String} : row.toSubstring.trimLeft.dropPrefix? "|>".toSubstring = none ↔ PlainRow row := by
  constructor
  · intro no raw part; rw [payload_iff.mpr ⟨_,part,rfl⟩] at no; cases no
  · intro none_
    cases mark : row.toSubstring.trimLeft.dropPrefix? "|>".toSubstring with
    | none => rfl
    | some _ =>
      obtain ⟨raw,part,_⟩ := payload_iff.mp mark
      exact (none_ raw part).elim

end Assembly

end ViveProofs.Parser.Family
