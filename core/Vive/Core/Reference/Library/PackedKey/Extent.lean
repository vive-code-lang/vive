-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Query

namespace Vive.Core.Reference.Library.PackedKey.Extent
open Machine

theorem groups (n : Nat) (fit : n<2^64) : n.toUInt64 >>> 3 = (n/8).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight,UInt64.toNat_ofNat_of_lt' fit,UInt64.toNat_ofNat_of_lt' (show n/8<2^64 by omega)]
  simp [Nat.shiftRight_eq_div_pow]

theorem tailSize (n : Nat) (fit : n<2^64) : n.toUInt64 &&& 7 = (n%8).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and,UInt64.toNat_ofNat_of_lt' fit,UInt64.toNat_ofNat_of_lt' (show n%8<2^64 by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod n 3

private def extra (n : Nat) : UInt64 := if n%8=0 then 0 else 1
theorem size (n : Nat) : (n/8).toUInt64+extra n = (extent n).toUInt64 := by
  rw [extent_split]
  unfold extra;split <;> exact (UInt64.ofNat_add ..).symm

def code : List Instr :=
  [.step (.bin .shr 2 (.reg 0) (.lit 3)) 1 1,
   .step (.bin .band 3 (.reg 0) (.lit 7)) 2 2,
   .step (.select .eq 4 (.reg 3) (.lit 0) (.lit 0) (.lit 1)) 3 3,
   .step (.bin .add 1 (.reg 2) (.reg 4)) 4 4,.ret true]

def args (n : Nat) (v : Option Value) := #[word n.toUInt64,v]

theorem rounded (c : Body q code 3) (n : Nat) (fit : n<2^64) :
    Returns p pol 5 (frame q (args n none)) m true (args n (word (extent n).toUInt64)) m := by
  let row (v a b d : Option Value := none) := #[word n.toUInt64,v,a,b,d]
  let a := word (n/8).toUInt64
  let b := word (n%8).toUInt64
  let last := word (extra n)
  let out := word (extent n).toUInt64
  have full : runOp pol (row none) m (.bin .shr 2 (.reg 0) (.lit 3))=.ok ⟨true,row none a,m⟩ := by
    unfold a
    rw [←groups n fit];rfl
  have tail_ : runOp pol (row none a) m (.bin .band 3 (.reg 0) (.lit 7))=.ok ⟨true,row none a b,m⟩ := by
    unfold b
    rw [←tailSize n fit];rfl
  have pick : runOp pol (row none a b) m (.select .eq 4 (.reg 3) (.lit 0) (.lit 0) (.lit 1))=
      .ok ⟨true,row none a b last,m⟩ := by
    change (do
      let w ← readArg (row none a b) (if IR.Cmp.eq.eval (n%8).toUInt64 0 then .lit 0 else .lit 1)
      pure (Effect.mk true ((row none a b).set! 4 (word w)) m))=_
    unfold last extra
    by_cases h : n%8=0
    · rw [if_pos h,h];rfl
    · have no : (n%8).toUInt64 ≠ 0 := by
        intro e
        have size := congrArg UInt64.toNat e
        rw [UInt64.toNat_ofNat_of_lt' (show n%8<2^64 by omega)] at size
        exact h size
      rw [if_neg h,show IR.Cmp.eq.eval _ _=false from beq_eq_false_iff_ne.mpr no]
      rfl
  have add : runOp pol (row none a b last) m (.bin .add 1 (.reg 2) (.reg 4))=
      .ok ⟨true,row out a b last,m⟩ := by unfold out;rw [←size];rfl
  rw [frame,entry_vacant_locals c.vacant]
  exact ⟨row out a b last,(step (c.site 0) full).trans ((step (c.site 1) tail_).trans
    ((step (c.site 2) pick).trans ((step (c.site 3) add).trans (ret (c.site 4))))),rfl⟩

end Vive.Core.Reference.Library.PackedKey.Extent
