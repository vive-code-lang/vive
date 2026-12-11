-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

/-! Loop gates shared by the native optimizer and the scheduler model. -/

namespace Vive.Analysis

open Core.IR

namespace LoopVersion

/-- A hot iteration executes the original comparison and tests the same index
    against each participating owner's current length. -/
structure Guard where
  index : Nat
  limit : Arg
  owners : List Nat

def Guard.passes (g : Guard) (i n : UInt64) (length : Nat → Nat) :=
  decide (i < n) && g.owners.all (fun s => decide (i.toNat < length s))

/-- When the cursor is strictly below the stop, the comparison outcome
    depends only on its operation and operand order. -/
def prefixArm (cmp : Cmp) (reversed : Bool) : Bool :=
  match cmp with | .eq => false | .lt | .le => !reversed

def ordered (reversed : Bool) (a b : α) := if reversed then (b,a) else (a,b)

end LoopVersion

namespace RangeVersion

/-- At external entry, the loop's cursor is at or below its stop word, and
    the stop word is a legal index in the owner. -/
structure Guard where
  index : Nat
  limit : Arg
  owner : Nat

def Guard.operands (g : Guard) : LoopVersion.Guard := ⟨g.index,g.limit,[g.owner]⟩
def Guard.passes (_ : Guard) (i n : UInt64) (length : Nat) := decide (i ≤ n) && decide (n.toNat < length)

end RangeVersion

end Vive.Analysis
