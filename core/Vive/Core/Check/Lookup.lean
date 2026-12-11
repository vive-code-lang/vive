-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

/-! Names in a linked declaration scope resolve in source order. -/
namespace Vive.Core.Check

def findProc (p : Program) (name : String) : Result Proc :=
  (findDecl? p.procs Proc.name name).elim (.error s!"unknown procedure '{name}'") .ok

@[inline] def requireRecord (name : String) (found : Option Record) : Result Record :=
  found.elim (.error s!"unknown record '{name}'") .ok

def findRecord (p : Program) (name : String) : Result Record :=
  requireRecord name (findDecl? p.records Record.name name)

theorem findRecord_iff : findRecord p n = .ok r ↔ findDecl? p.records Record.name n = some r := by
  unfold findRecord requireRecord
  cases findDecl? p.records Record.name n <;> simp

end Vive.Core.Check
