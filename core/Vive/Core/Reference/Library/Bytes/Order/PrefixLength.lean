-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Lanes.First
import Vive.Core.Reference.Library.Bytes.Order.Guard.Loop
import Vive.Core.CopyBytes.Fields

/-! A complete group matches up to the first difference. In a
    little-endian word the first nonzero XOR byte locates it. -/
namespace Vive.Core.Reference.Library.Bytes.Order.PrefixLength
open Lanes

def cut (v : ByteView) (a n : Nat) : ByteView := {v with start := v.start+a,length := n}
def group (p : Pair) (a n : Nat) : Pair := ⟨cut p.left a n,cut p.right a n,p.memory⟩
def diff (p : Pair) (a : Nat) := p.left.wordAt p.memory a .u64le ^^^ p.right.wordAt p.memory a .u64le

private theorem span (p : Pair) (fits : a+n≤p.common) (begin_ : a≤p.first) :
    (∀ j<n,p.a (a+j)=p.b (a+j)) ↔ a+n≤p.first := by
  constructor
  · intro same
    apply Nat.le_of_not_gt; intro beyond
    have wrong := p.differs (by omega)
    have eq := same (p.first-a) (by omega)
    rw [show a+(p.first-a)=p.first by omega] at eq
    exact wrong eq
  · exact fun ok j lt => p.before (by omega)

theorem equalGroup (p : Pair) (fits : a+n≤p.common) (begin_ : a≤p.first) :
    Guard.same (group p a n) ↔ a+n≤p.first := by
  rw [Guard.same_iff,←span p fits begin_]
  simp [group,cut,Pair.a,Pair.b,Pair.common,byte,Nat.add_assoc]

private theorem selected (v : ByteView) (m : Memory) (a : Nat) (lt : j<8) :
    lane (v.wordAt m a .u64le) j=byte m v (a+j) := by
  rw [asShift _ lt]
  have e := CopyBytes.lane_roundtrip v m a j .u64le lt
  change (v.wordAt m a .u64le >>> (Endian.bits j).toUInt64).toUInt8 = _ at e
  simpa [byte,Nat.add_assoc] using e

private theorem zero (p : Pair) (a : Nat) (lt : j<8) :
    lane (diff p a) j=0 ↔ p.a (a+j)=p.b (a+j) := by
  rw [diff,bxor,UInt8.xor_eq_zero_iff,selected _ _ _ lt,selected _ _ _ lt]

theorem equalWord (p : Pair) (fits : a+8≤p.common) (begin_ : a≤p.first) :
    diff p a=0 ↔ a+8≤p.first := by
  rw [←span p fits begin_]
  constructor
  · intro e j lt; apply (zero p a lt).mp; rw [e,zeroAt]
  · intro all; apply equal; intro j lt; rw [zeroAt,zero p a lt]; exact all j lt

theorem mismatch (p : Pair) (fits : a+8≤p.common) (begin_ : a≤p.first) (hit : p.first<a+8) :
    (Vive.BitEnd.low.count (diff p a)).toNat/8=p.first-a := by
  apply firstNonzero _ (by omega)
  · rw [ne_eq,zero _ _ (by omega),show a+(p.first-a)=p.first by omega]
    exact p.differs (by omega)
  · intro j lt; exact (zero _ _ (by omega)).mpr (p.before (by omega))

end Vive.Core.Reference.Library.Bytes.Order.PrefixLength
