-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Tables.Rows

/-! A table declaration produces one immutable lookup worker. Its
    two exits and the serialized words are fixed by the source. -/
namespace ViveProofs.CoreSyntax.Physical.Tables
open Vive.Core (WordWidth Line WordTable Proc)
open Vive.Core.TableSpec (maxCount)
open Header (bind_iff)

def Contents (t : WordTable) (lines : List Line) :=
  Rows t.width lines t.words.toList ∧ 0 < t.words.size ∧ t.words.size ≤ maxCount

def Declared (name file loc : String) (hidden : Bool) (w : WordWidth) (src : List Line) (p : Proc) (sourceName := name) :=
  ∃ data, Contents ⟨w,data⟩ src ∧ p = WordTable.worker name file loc hidden ⟨w,data⟩ sourceName

private theorem nonempty {xs : Array UInt64} : xs.isEmpty = false ↔ 0 < xs.size := by
  change (xs.size == 0) = false ↔ _
  rw [beq_eq_false_iff_ne]; omega

theorem procedure_iff (src : Array Line) :
    WordTable.procedure name file loc hidden w src sourceName = .ok p ↔ Declared name file loc hidden w src.toList p sourceName := by
  unfold WordTable.procedure
  rw [bind_iff]
  constructor
  · rintro ⟨data,read,last⟩
    obtain ⟨ok,bound⟩ := (rows_iff src).mp read
    dsimp only at last
    split at last
    · cases last
    · rename_i size
      cases last
      exact ⟨data,⟨ok,nonempty.mp (Bool.eq_false_iff.mpr size),bound⟩,rfl⟩
  · rintro ⟨data,⟨ok,size,bound⟩,rfl⟩
    refine ⟨data,(rows_iff src).mpr ⟨ok,bound⟩,?_⟩
    simp [nonempty.mpr size,pure,Except.pure,bind,Except.bind]

theorem Declared.lookup (h : Declared name file loc hidden wd src p sourceName) :
    ∃ table, table.width = wd ∧ Contents table src ∧
      p.name = name ∧ p.origin = file ∧ p.isPrivate = hidden ∧
      p.labels = [("outside",2)] ∧ p.yes = ["index"] ∧ p.no = ["index"] ∧
      p.body.toList.map Line.words = [["table.lookup","index","else","outside"],["return","ok"],["return","err"]] ∧
      p.body.toList.map Line.literalTable = [some table,none,none] := by
  obtain ⟨_,entries,rfl⟩ := h
  exact ⟨_,rfl,entries,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ViveProofs.CoreSyntax.Physical.Tables
