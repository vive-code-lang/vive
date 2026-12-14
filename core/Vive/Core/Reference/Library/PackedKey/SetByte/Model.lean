-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Edit.Read

namespace Vive.Core.Reference.Library.PackedKey.SetByte
open Bytes.Lanes

structure Input extends Element.Input where
  byte : UInt64

namespace Input
variable (x : Input)
def edit : Edit.Request := ⟨x.toInput,x.byte <<< 56,1⟩
def narrow := decide (x.byte≤255)
def ok := x.narrow && decide x.edit.valid
def result := if x.narrow then x.edit.result else x.k
def args (k : Key) := #[some (ContentKey.stored k),word x.i,word x.byte]
def spec : Adapter.Call := ⟨x.args x.k,x.mem,x.policy,0,x.ok,x.args x.result,x.mem⟩

theorem allowed : x.ok ↔ x.byte.toNat<256 ∧ x.i.toNat<x.k.size.toNat := by
  simp only [ok,narrow,Bool.and_eq_true_iff,decide_eq_true_eq,UInt64.le_iff_toNat_le]
  change (x.byte.toNat≤255 ∧ x.i.toNat+1≤x.k.size.toNat ∧ 1≤8) ↔ _
  omega

private theorem high : bytes x.edit.wire 0=x.byte.toUInt8 := by
  change lane (forward x.byte 7) 7=_
  rw [up _ (by decide) (by decide),if_pos (by decide)]
  change lane x.byte 0=_
  rw [asShift _ (by decide)]
  simp [Endian.bits]

theorem changed (h : x.ok) : x.result.octet i=if i=x.i.toNat then x.byte.toUInt8 else x.k.octet i := by
  obtain ⟨yes,ok⟩ := Bool.and_eq_true_iff.mp h
  rw [result,if_pos yes,x.edit.updates (of_decide_eq_true ok)]
  change (if x.i.toNat≤i ∧ i<x.i.toNat+1 then bytes x.edit.wire (i-x.i.toNat) else x.k.octet i)=_
  by_cases e : i=x.i.toNat
  · rw [if_pos (by omega),if_pos e,e,Nat.sub_self,x.high]
  · rw [if_neg (by omega),if_neg e]

theorem kept (h : x.ok=false) : x.result=x.k := by
  unfold result;split
  · rename_i yes
    have no : ¬x.edit.valid := by simpa [ok,yes] using h
    simp only [Edit.Request.result,no,false_and,↓reduceIte];rfl
  · rfl
end Input
end Vive.Core.Reference.Library.PackedKey.SetByte
