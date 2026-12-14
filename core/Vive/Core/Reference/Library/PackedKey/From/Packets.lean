-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Query

/-! Unwritten packets retain their zero fill. -/
namespace Vive.Core.Reference.Library.PackedKey.Query
def filled (r : Query) (n : Nat) :=
  ((List.range (extent r.len)).map fun i => if i<n then r.packet i else 0).toArray
theorem widthFilled (r : Query) (n : Nat) : (r.filled n).size=extent r.len := by simp [filled]
theorem readFilled (r : Query) (n i : Nat) (lt : i<(r.filled n).size) :
    (r.filled n)[i] = if i<n then r.packet i else 0 := by simp [filled]

theorem empty (r : Query) : r.filled 0=Array.replicate (extent r.len) 0 := by
  apply Array.ext (by simp [widthFilled])
  intro i h h';rw [readFilled,if_neg (Nat.not_lt_zero _)];simp

theorem write (r : Query) (inside : i<extent r.len) : (r.filled i).set! i (r.packet i)=r.filled (i+1) := by
  have fit : i<(r.filled i).size := by rw [widthFilled];exact inside
  rw [Array.set!_eq_setIfInBounds,Array.setIfInBounds,dif_pos fit]
  apply Array.ext (by simp [widthFilled])
  intro j h h'
  rw [readFilled]
  by_cases e : j=i
  · subst j;rw [Array.getElem_set_self,if_pos (by omega)]
  · rw [Array.getElem_set_ne fit (show j<(r.filled i).size by simpa using h) (Ne.symm e),readFilled]
    by_cases lt : j<i
    · rw [if_pos lt,if_pos (by omega)]
    · rw [if_neg lt,if_neg (by omega)]

theorem done (r : Query) : r.filled (extent r.len)=r.words.toArray := by
  apply Array.ext (by simp [widthFilled])
  intro i h h'
  rw [readFilled,if_pos (by rwa [widthFilled] at h)]
  simp [words]

def carry (r : Query) (owner i : Nat) := some (Value.owner owner (r.filled i))
theorem store (r : Query) (owner : Nat) (inside : i<extent r.len) (s : Slots)
    (slot : liveAt s d= .ok (.owner owner (r.filled i)))
    (pos : readArg s k= .ok i.toUInt64) (data : readArg s a= .ok (r.packet i)) :
    runOp r.policy s r.mem (.store d k a)=.ok ⟨true,s.set! d (r.carry owner (i+1)),r.mem⟩ := by
  have fit : i<2^64 := by have n : r.len<2^64:=r.sized;unfold extent at inside;omega
  simp only [runOp,slot,pos,data,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' fit,
    widthFilled,if_neg (Nat.not_le_of_lt inside),write r inside,carry]

end Vive.Core.Reference.Library.PackedKey.Query
