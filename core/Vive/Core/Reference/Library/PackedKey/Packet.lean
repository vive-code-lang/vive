-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Extent
import Vive.Core.Reference.Library.PackedKey.Suffix.Read

namespace Vive.Core.Reference.Library.PackedKey
namespace Query
def group (r : Query) := r.len/8
def rem (r : Query) := r.len%8
def width (r : Query) := extent r.len
theorem fits (r : Query) : r.width < 2^64 := by
  have h : r.len<2^64 := r.sized
  unfold width extent; omega
theorem split (r : Query) : r.width=r.group+if r.rem=0 then 0 else 1 := extent_split _
theorem complete (r : Query) : r.group≤r.width := by unfold group width extent;omega

theorem small (r : Query) : r.group < 2^64 := Nat.lt_of_le_of_lt r.complete r.fits
theorem div (r : Query) : r.len.toUInt64 / 8 = r.group.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div,UInt64.toNat_ofNat_of_lt' r.sized,UInt64.toNat_ofNat_of_lt' r.small]
  rfl
theorem mod (r : Query) : r.len.toUInt64 % 8 = r.rem.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod,UInt64.toNat_ofNat_of_lt' r.sized,UInt64.toNat_ofNat_of_lt' (show r.rem<2^64 by unfold rem;omega)]
  rfl
theorem stride (i : Nat) : i.toUInt64 * 8 = (8*i).toUInt64 := by
  rw [Nat.mul_comm 8];exact (UInt64.ofNat_mul ..).symm

theorem nonzero (r : Query) (h : r.rem≠0) : r.rem.toUInt64 ≠ 0 := by
  intro w
  have t := congrArg UInt64.toNat w
  rw [UInt64.toNat_ofNat_of_lt' (show r.rem<2^64 by unfold rem;omega)] at t
  exact h t

def state (r : Query) (i : Nat) :=
  (r.words.take i).foldl Digest.update (Digest.update Digest.seed r.width.toUInt64)
theorem first (r : Query) : r.state 0=Digest.update Digest.seed r.width.toUInt64 := by simp [state]
theorem next (r : Query) (i : Nat) (in_ : i<r.width) :
    r.state (i+1)=Digest.update (r.state i) (r.packet i) := by
  have take : r.words.take (i+1)=r.words.take i ++ [r.packet i] := by
    rw [List.take_add_one,get r in_];rfl
  simp [state,take]
theorem finish (r : Query) (id : Nat) :
    ContentKey.digest (r.key id)=Vive.Collections.mixKey (Digest.update (r.state r.width) r.len.toUInt64) := by
  change Vive.Collections.mixKey (Digest.update (OwnerKey.Key.fold _ _) _) = _
  simp only [OwnerKey.Key.fold,key,state,width,List.size_toArray,List.toList_toArray,←count r,List.take_length]

theorem load (r : Query) (i : Nat) (inside : i<r.group) (s : Slots)
    (src : liveAt s from_= .ok (.byteView r.view)) (pos : readArg s a= .ok (8*i).toUInt64) :
    runOp r.policy s r.mem (.byteLoad dst from_ a .u64be)=
      .ok ⟨true,s.set! dst (word (r.packet i)),r.mem⟩ := by
  unfold group at inside
  have room : 8*i+ByteLayout.u64be.bytes≤r.len := by change 8*i+8≤r.len;omega
  rw [Suffix.read r .u64be s _ room src pos,UTF8.Prefix.field,Bytes.Lanes.full,packet,Nat.min_eq_right (by omega)]
  rfl

theorem complete_words (r : Query) : r.group≤ContentKey.units r.key := by
  change r.group≤r.words.toArray.size
  rw [List.size_toArray,r.count];exact r.complete

end Query
end Vive.Core.Reference.Library.PackedKey
