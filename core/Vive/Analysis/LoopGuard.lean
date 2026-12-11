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

/-- An outside edge into the header can run an entry gate. Internal hot
    backedges stay in the same copy, and every other external edge stays raw. -/
@[inline] def target (contains : Nat → Bool) (header size : Nat) (gate hot : Bool) (pc dst : Nat) :=
  let space := if hot then (if dst == header || contains dst then 1 else 0)
               else if dst == header && pc != header && !contains pc then (if gate then 2 else 1) else 0
  space * size + dst

theorem target_source (contains : Nat → Bool) {size : Nat} (present : dst < size) :
    target contains header size gate hot pc dst % size = dst := by
  unfold target
  simp [Nat.add_mod, Nat.mod_eq_of_lt present]

theorem gate_on_entry (contains : Nat → Bool) {size : Nat} (outside : contains pc = false) (other : pc ≠ header) :
    target contains header size true false pc header = 2 * size + header := by simp [target, outside, other]

theorem raw_nonheader (contains : Nat → Bool) {size : Nat} (other : dst ≠ header) :
    target contains header size gate false pc dst = dst := by simp [target, other]

theorem hot_backedge (contains : Nat → Bool) {size : Nat} :
    target contains header size gate true pc header = size + header := by simp [target]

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
