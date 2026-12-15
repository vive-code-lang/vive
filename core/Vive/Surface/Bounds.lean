-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Comparison

namespace Vive.Surface
open Vive.Core.IR

def wordMax : Nat := 2^64-1

/-- A Surface comparison selects a Core comparator, operand order and
    which successor receives the true branch. -/
structure Comparison where
  op : Cmp
  swapped : Bool := false
  reversed : Bool := false
  deriving Inhabited

def comparison? : String → Option Comparison
  | "==" => some ⟨.eq,false,false⟩ | "!=" => some ⟨.eq,false,true⟩
  | "<" => some ⟨.lt,false,false⟩ | ">" => some ⟨.lt,true,false⟩
  | "<=" => some ⟨.le,false,false⟩ | ">=" => some ⟨.le,true,false⟩
  | _ => none

def Comparison.operands (c : Comparison) (x y : String) : String × String × String :=
  let op := match c.op with | .eq => "eq" | .lt => "lt" | .le => "le"
  if c.swapped then (op,y,x) else (op,x,y)

end Vive.Surface
