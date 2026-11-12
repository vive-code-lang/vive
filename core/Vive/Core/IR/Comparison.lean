-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

namespace Vive.Core.IR

/-- Decide an unsigned comparison if it has the same answer throughout both intervals. -/
def Cmp.onIntervals (c : Cmp) (alo ahi blo bhi : UInt64) : Option Bool :=
  match c with
  | .eq => if ahi < blo || bhi < alo then some false else
    if alo == ahi && blo == bhi then some (alo == blo) else none
  | .lt => if ahi < blo then some true else if bhi ≤ alo then some false else none
  | .le => if ahi ≤ blo then some true else if bhi < alo then some false else none

/-- The relation known on a taken CFG edge, expressed with the queried
    operand on the left. Consumers need no branch-polarity or opcode tables. -/
inductive WordRelation where
  | equal | different | less | atMost | greater | atLeast
  deriving DecidableEq, Inhabited

def Cmp.edge : Cmp → Bool → WordRelation
  | .eq, true => .equal | .eq, false => .different
  | .lt, true => .less | .lt, false => .atLeast
  | .le, true => .atMost | .le, false => .greater

namespace WordRelation

def flip : WordRelation → WordRelation
  | .equal => .equal | .different => .different
  | .less => .greater | .greater => .less
  | .atMost => .atLeast | .atLeast => .atMost

def holds : WordRelation → Nat → Nat → Prop
  | .equal, a, b => a = b | .different, a, b => a ≠ b
  | .less, a, b => a < b | .greater, a, b => b < a
  | .atMost, a, b => a ≤ b | .atLeast, a, b => b ≤ a

def impliesLE : WordRelation → Bool
  | .equal | .less | .atMost => true
  | _ => false

theorem le_of_edge {r : WordRelation} (edge : r.holds a b) (ordered : r.impliesLE = true) :
    a ≤ b := by cases r <;> simp_all [holds,impliesLE] <;> omega

def lowerBound : WordRelation → Nat → Nat
  | .equal, k | .atLeast, k => k
  | .greater, k => k+1
  | .different, 0 => 1
  | _, _ => 0

def upperBound : WordRelation → Nat → Nat
  | .equal, k | .atMost, k => k
  | .less, k => k-1
  | _, _ => UInt64.size-1

theorem flip_sound {r : WordRelation} (h : r.holds a b) : r.flip.holds b a := by
  cases r <;> simp_all [holds,flip] <;> omega

theorem lower_sound {r : WordRelation} (h : r.holds a b) : r.lowerBound b ≤ a := by
  cases r <;> cases b <;> simp_all [holds,lowerBound] <;> omega

theorem upper_sound {r : WordRelation} (h : r.holds a b) (word : a < UInt64.size) :
    a ≤ r.upperBound b := by
  change a < 18446744073709551616 at word
  cases r <;> simp_all [holds,upperBound] <;> omega

end WordRelation

theorem Cmp.edge_sound (cmp : Cmp) (a b : UInt64) : (cmp.edge (cmp.eval a b)).holds a.toNat b.toNat := by
  cases taken : cmp.eval a b <;> cases cmp <;>
    simp_all [Cmp.eval,Cmp.edge,WordRelation.holds,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,
      ← UInt64.toNat_inj] <;> omega

end Vive.Core.IR
