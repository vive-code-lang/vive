-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

/-! Names in a linked declaration scope resolve in source order. -/
namespace Vive.Core.Check

def findProc (p : Program) (name : String) : Result Proc :=
  (findDecl? p.procs Proc.name name).elim (.error s!"unknown procedure '{name}'") .ok

@[inline] def indexedRecord (names : String → Option Record) (name : String) : Result Record :=
  (names name).elim (.error s!"unknown record '{name}'") .ok

theorem indexedRecord_option : (indexedRecord names n).toOption = names n := by
  unfold indexedRecord
  cases names n <;> rfl

def findRecord (p : Program) (name : String) : Result Record :=
  indexedRecord (findDecl? p.records Record.name) name

theorem findRecord_iff : findRecord p n = .ok r ↔ findDecl? p.records Record.name n = some r := by
  unfold findRecord indexedRecord
  cases findDecl? p.records Record.name n <;> simp

end Vive.Core.Check
