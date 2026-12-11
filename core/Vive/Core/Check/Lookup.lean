-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Core.Check.Type

/-! Names in a linked declaration scope resolve in source order. -/
namespace Vive.Core.Check

def findProc (p : Program) (name : String) : Result Proc :=
  (findDecl? p.procs Proc.name name).elim (.error s!"unknown procedure '{name}'") .ok

def findRecord (p : Program) (name : String) : Result Record :=
  requireRecord name (findDecl? p.records Record.name name)

theorem findRecord_iff : findRecord p n = .ok r ↔ findDecl? p.records Record.name n = some r :=
  requireRecord_iff

end Vive.Core.Check
