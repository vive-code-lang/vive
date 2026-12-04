-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.SurfaceRegion.First
import ViveProofs.CoreSyntax.Composition.Rows

/-! The first active row selects a value, destination or frame
    opening. The production brace reader captures the payload and
    finds the original Core end row after its trailing trivia. -/
namespace ViveProofs.CoreSyntax.Composition.SurfaceRegion
open Vive.Source (lineTokens)
open Vive.Source.Rows (Row)
open Vive.Source.Braced (ending)
open Embedded (Opening Capture ending_at_iff)
open Text (Suffix)

structure Region where
  first : Row
  mixed : Bool
  dest : Option String
  last : Row
  code : String

def read (path text : String) : Option Region :=
  if let some r := first? text then
    if let some (m,d) := opening? (lineTokens r.slice) then
      if let .ok (some (last,code)) := ending r path m then some ⟨r,m,d,last,code⟩ else none
    else none
  else none

structure Located (text : String) (x : Region) : Prop where
  first : First text x.first
  opening : Opening (lineTokens x.first.slice) x.mixed x.dest
  capture : ∃ src, Suffix text x.first.after.byte src ∧ Capture x.first src x.mixed x.last x.code

theorem read_iff : read path text = some x ↔ Located text x := by
  constructor
  · intro h
    unfold read at h
    split at h <;> try contradiction
    rename_i row start_
    split at h <;> try contradiction
    rename_i m d op
    split at h <;> try contradiction
    rename_i last code capture
    cases h
    have first := first_iff.mp start_
    exact ⟨first,opening_iff.mp op,(ending_at_iff first.authored).mp capture⟩
  · rintro ⟨first,op,capture⟩
    have area := (ending_at_iff (path := path) first.authored).mpr capture
    simp [read,first_iff.mpr first,opening_iff.mpr op,area]

/-- A visible opening selects brace-aware boundary discovery,
    so even an end word in a Surface comment belongs to the body. -/
def width? (rs : List String) : Option Nat := do
  let intro_ ← rs.find? (fun row => !(words false row).isEmpty)
  if let some _ := opening? (words false intro_) then
    return (← read "<region>" (printRows rs)).last.number
  else none

end ViveProofs.CoreSyntax.Composition.SurfaceRegion
