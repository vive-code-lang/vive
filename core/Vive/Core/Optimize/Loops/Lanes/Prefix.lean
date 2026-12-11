-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Comparison
import Vive.Core.Optimize.Loops.Lanes.Terms

namespace Vive.Core.Loops.Lanes

/-- The lanes that pass a comparison between the unit counter and a uniform
    word form a prefix of the fitted group, or the complement of one. -/
structure PrefixTest where
  bound : Arg
  inclusive : Bool
  inside : Bool
  deriving Inhabited

def PrefixTest.ofComparison (cmp : Cmp) (counterFirst takeTrue : Bool) (bound : Arg) : Option PrefixTest :=
  let edge := cmp.edge takeTrue
  match (if counterFirst then edge else edge.flip) with
  | .less => some ⟨bound,false,true⟩
  | .atMost => some ⟨bound,true,true⟩
  | .greater => some ⟨bound,true,false⟩
  | .atLeast => some ⟨bound,false,false⟩
  | .equal | .different => none

def Test.prefix? (test : Test) (counter : Nat) (cursors : Array Nat) : Option PrefixTest := do
  let uniform : Value → Option Arg := fun
    | .literal n => some (.lit n)
    | .input i => if cursors.contains i then none else some (.reg i)
    | .term _ => none
  if test.left == .input counter then
    PrefixTest.ofComparison test.cmp true test.takeTrue (← uniform test.right)
  else if test.right == .input counter then
    PrefixTest.ofComparison test.cmp false test.takeTrue (← uniform test.left)
  else none

/-- Subtract only an ordered pair and clip before adding the inclusive endpoint. -/
def PrefixTest.count (inclusive : Bool) (first bound width : Nat) : Nat :=
  if bound < first then 0 else if width ≤ bound - first then width
  else bound - first + (if inclusive then 1 else 0)

end Vive.Core.Loops.Lanes
