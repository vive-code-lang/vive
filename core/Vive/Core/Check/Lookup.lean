-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

/-! Names in a linked declaration scope resolve in source order. -/
namespace Vive.Core.Check

def findProc (p : Program) (name : String) : Result Proc :=
  (findDecl? p.procs Proc.name name).elim (.error s!"unknown procedure '{name}'") .ok

def indexedRecord (names : String → Option Record) (n : String) : Result Record :=
  (names n).elim (.error s!"unknown record '{n}'") .ok

def findRecord (p : Program) (name : String) : Result Record :=
  (findDecl? p.records Record.name name).elim (.error s!"unknown record '{name}'") .ok

end Vive.Core.Check
