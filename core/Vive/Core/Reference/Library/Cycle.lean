-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

/-! Distances and positions within one circuit of indexed storage. -/
namespace Vive.Core.Reference.Library.Cycle

def next (n i : Nat) := if i+1 = n then 0 else i+1
def distance (n a b : Nat) := if a ≤ b then b-a else n+b-a
def after (n a d : Nat) := if a+d < n then a+d else a+d-n

theorem distance_lt (aok : a < n) (bok : b < n) : distance n a b < n := by
  unfold distance; split <;> omega

theorem after_lt (aok : a < n) (dok : d < n) : after n a d < n := by
  unfold after; split <;> omega

theorem after_distance (aok : a < n) (bok : b < n) : after n a (distance n a b) = b := by
  unfold after distance
  split <;> split <;> omega

theorem distance_after (aok : a < n) (dok : d < n) : distance n a (after n a d) = d := by
  unfold distance after
  split <;> split <;> omega

theorem after_succ (aok : a < n) (dok : d+1 < n) :
    next n (after n a d) = after n a (d+1) := by
  unfold next after
  split <;> split <;> split <;> omega

end Vive.Core.Reference.Library.Cycle
