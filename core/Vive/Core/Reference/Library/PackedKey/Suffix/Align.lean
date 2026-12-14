-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Suffix.Code

namespace Vive.Core.Reference.Library.PackedKey.Suffix
open Machine Bytes.Lanes UTF8.Prefix

theorem shifted (a : UInt64) (n : Nat) (lt : n<8) :
    IR.Bin.shl.eval a (8*n).toUInt64=forward a n := by
  have small : (8*n).toUInt64 < 64 := UInt64.lt_iff_toNat_lt.mpr (by
    rw [UInt64.toNat_ofNat_of_lt' (show 8*n<2^64 by omega)]
    change 8*n<64;omega)
  simp only [IR.Bin.eval,UInt64.mod_eq_of_lt small]
  rfl

theorem read (r : Query) (l : ByteLayout) (s : Slots) (ix : Nat) {id : Nat} (inside : ix+l.bytes≤r.len)
    (src : liveAt s id = .ok (.byteView r.view)) (arg : readArg s a = .ok ix.toUInt64) :
    runOp r.policy s r.mem (.byteLoad dst id a l)=.ok ⟨true,s.set! dst (word (field r ix l)),r.mem⟩ := by
  have small : ix.toUInt64.toNat=ix := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (show ix≤r.len by omega) r.sized)
  have room : ¬r.view.length<ix+l.bytes := Nat.not_lt.mpr inside
  simp only [runOp,readByteView,src,arg,small,bind,Except.bind,pure,Except.pure,if_neg room,word,field]

variable {r : Query} {p : Checked} {q : CheckedProc} (x : Area r) (h : Bound x.layout q)

include h in
theorem pad (s : State) (short : r.len%8≠0)
    (rest : ∀ s,Runs p r q x n 29 (word (r.packet (r.len/8))) s dst) :
    Runs p r q x (n+3) 26 (word (joined r)) s dst := by
  let k := 8-r.len%8
  let v := word (joined r)
  let a := {s with pad:=word k.toUInt64}
  let b := {a with shift:=word (8*k).toUInt64}
  let slot := x.layout.slot
  have sub : runOp r.policy (x.fill v s) r.mem (.bin .sub (slot 21) (.lit 8) (.reg (slot 0)))=
      .ok ⟨true,x.fill v a,r.mem⟩ := by
    have yes : k.toUInt64=8-(r.len%8).toUInt64 := UInt64.ofNat_sub (show r.len%8≤8 by omega)
    unfold a;rw [yes];obtain ⟨l,t⟩:=x;cases l <;> rfl
  have mul : runOp r.policy (x.fill v a) r.mem (.bin .mul (slot 22) (.reg (slot 21)) (.lit 8))=
      .ok ⟨true,x.fill v b,r.mem⟩ := by
    have yes : (8*k).toUInt64=k.toUInt64*8 := by rw [Nat.mul_comm 8];exact UInt64.ofNat_mul ..
    unfold b;rw [yes];obtain ⟨l,t⟩:=x;cases l <;> rfl
  have eq : IR.Bin.shl.eval (joined r) (8*k).toUInt64=r.packet (r.len/8) := by
    let z : UTF8.Cursor := ⟨r,8*(r.len/8),by omega⟩
    have room : z.room=r.len%8 := by change r.len-8*(r.len/8)=_;omega
    have seen := UTF8.Prefix.suffix z (by omega) (by omega)
    rw [room] at seen
    rw [shifted _ _ (by unfold k;omega)];exact seen
  have shift : runOp r.policy (x.fill v b) r.mem (.bin .shl (slot 2) (.reg (slot 2)) (.reg (slot 22)))=
      .ok ⟨true,x.fill (word (r.packet (r.len/8))) b,r.mem⟩ := by
    rw [←eq];obtain ⟨l,t⟩:=x;cases l <;> rfl
  exact Returns.before (rest b) ((step (h 26 (by decide)) sub).trans
    ((step (h 27 (by decide)) mul).trans (step (h 28 (by decide)) shift)))

end Vive.Core.Reference.Library.PackedKey.Suffix
