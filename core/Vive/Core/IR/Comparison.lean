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

@[inline] def Cmp.edge : Cmp → Bool → WordRelation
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

/-- Lower and upper operands, when this edge gives a strict order. -/
@[inline] def strictOperands? (r : WordRelation) (a b : α) : Option (α × α) :=
  match r with
  | .less => some (a,b)
  | .greater => some (b,a)
  | _ => none

def impliesLE : WordRelation → Bool
  | .equal | .less | .atMost => true
  | _ => false

def lowerBound : WordRelation → Nat → Nat
  | .equal, k | .atLeast, k => k
  | .greater, k => k+1
  | .different, 0 => 1
  | _, _ => 0

def upperBound : WordRelation → Nat → Nat
  | .equal, k | .atMost, k => k
  | .less, k => k-1
  | _, _ => UInt64.size-1

end WordRelation

/-- Candidate relation before the taken edge is known. -/
@[inline] def Cmp.strictCandidate? (fn : Cmp) (a b : α) :=
  (fn.edge true).strictOperands? a b <|> (fn.edge false).strictOperands? a b

/-- Which edge of a word comparison against a constant means exactly zero?
    Take the edge reached by zero, then ask whether its upper bound is zero. -/
@[inline] def Cmp.zeroEdge? (cmp : Cmp) (k : UInt64) (reversed : Bool) : Option Bool :=
  let z := if reversed then cmp.eval k 0 else cmp.eval 0 k
  let edge := cmp.edge z
  if (if reversed then edge.flip else edge).upperBound k.toNat == 0 then some z else none

end Vive.Core.IR
