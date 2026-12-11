-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.WordOpcodes
import ViveProofs.CoreSyntax.StorageOp.Fixed
import ViveProofs.CoreSyntax.SystemOp.Command

/-! Word arithmetic admits the common binary operators and
    unsigned high multiplication. A select embeds its comparison
    in the opcode itself. -/
namespace ViveProofs.CoreSyntax.StorageOp.WordOp
open Vive.Core
open Check (wordBin wordCmp)
open SystemOp (BinaryCode CompareCode)

inductive Binary : String → IR.Bin → Prop where
  | common (found : BinaryCode name op) : Binary name op
  | high : Binary "mulhi" .mulHi

theorem binary_iff : wordBin name = some op ↔ Binary name op := by
  constructor
  · unfold wordBin
    split
    · intro e; cases e; exact .high
    · intro e; exact .common (BinaryCode.read_iff.mp e)
  · intro h
    cases h with
    | high => rfl
    | common c => cases c <;> rfl

inductive Select : String → IR.Cmp → Prop where
  | eq : Select "select.eq" .eq
  | lt : Select "select.lt" .lt
  | le : Select "select.le" .le

theorem select_iff : (∃ c, name.splitOn "." = ["select",c] ∧ wordCmp c = some cmp) ↔ Select name cmp := by
  constructor
  · rintro ⟨c,eq,read⟩
    have e : name = "select." ++ c := congrArg String.mk ((Text.splitOn_two name '.').mp eq).1
    rw [e]
    cases CompareCode.read_iff.mp read <;> constructor
  · intro h; cases h
    case eq => exact ⟨"eq",(Text.splitOn_two _ '.').mpr ⟨rfl,by decide,by decide⟩,rfl⟩
    case lt => exact ⟨"lt",(Text.splitOn_two _ '.').mpr ⟨rfl,by decide,by decide⟩,rfl⟩
    case le => exact ⟨"le",(Text.splitOn_two _ '.').mpr ⟨rfl,by decide,by decide⟩,rfl⟩

theorem Binary.roles (code : Binary name op) : Fixed wordOps name [.place,.word,.word] := by
  cases code with
  | high => decide
  | common c => cases c <;> decide

theorem compare_roles (code : CompareCode name op) : Fixed wordOps name [.word,.word] := by
  cases code <;> decide

theorem Select.roles (code : Select name op) : Fixed wordOps name [.place,.word,.word,.word,.word] := by
  cases code <;> decide

end ViveProofs.CoreSyntax.StorageOp.WordOp
