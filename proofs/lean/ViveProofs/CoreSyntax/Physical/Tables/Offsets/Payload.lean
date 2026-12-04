-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Tables.Offsets.Contents
import ViveProofs.CoreSyntax.Physical.Tables.Linked

/-! A primary table has one exact decoded sequence per retained
    lexical row. Converting the row's source location preserves
    all its words. -/
namespace ViveProofs.CoreSyntax.Physical.Tables.Offsets
open Vive.Source (Line Declaration)
open Vive.Core (WordWidth)
open Vive.Frontend (locatedLine)
open Vive.Core.TableSpec (maxCount)
open Types (Each)

def Payload (wd : WordWidth) (d : Declaration) (xs : List (List UInt64)) :=
  Decoding wd d.body.toList xs ∧ 0 < xs.flatten.length ∧ xs.flatten.length ≤ maxCount

theorem local_rows (lines : List Line) : Each (Row w) (lines.map (locatedLine path)) chunks ↔ Decoding w lines chunks := by
  induction lines generalizing chunks with
  | nil => constructor <;> intro h <;> cases h <;> exact .nil
  | cons l ls ih =>
    constructor
    · intro h
      cases h with | cons first tail => exact .cons first (ih.mp tail)
    · intro h
      cases h with | cons first tail => exact .cons first (ih.mpr tail)

theorem payload_iff : Contents ⟨wd,data⟩ (body path d).toList ↔ ∃ xs, Payload wd d xs ∧ data.toList = xs.flatten := by
  simp only [Contents,body,Array.toList_map,Rows,Series,local_rows]
  constructor
  · rintro ⟨⟨xs,ok,e⟩,n,b⟩
    exact ⟨xs,⟨ok,by rw [e]; exact n,by rw [e]; exact b⟩,e.symm⟩
  · rintro ⟨xs,⟨ok,n,b⟩,e⟩
    rw [← e] at n b
    exact ⟨⟨xs,ok,e.symm⟩,n,b⟩

end ViveProofs.CoreSyntax.Physical.Tables.Offsets
