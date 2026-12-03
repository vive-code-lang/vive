-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Window.Model

/-! Symbolic comparisons in the packed scalar loop. The leading
    octet, byte count and all continuation checks denote their
    mathematical counterparts. -/
namespace Vive.Core.Reference.Library.UTF8.Window

open Adapter
inductive Name where | input | room | stop | used | work | fast
  deriving DecidableEq
abbrev Term := Formula Name
abbrev Tree := Formula.Tree Name
abbrev Test := Formula.Test Name
def fields (x : Current) : Name → UInt64
  | .input => x.p.bits | .room => x.p.room | .stop => x.p.limit.toUInt64 | .used => x.used.toUInt64
  | .work => x.w | .fast => if Mask.accepts x.p.bits then 1 else 0
def val (x : Current) (t : Term) := t.eval (fields x)
def truth (x : Current) (t : Test) := t.run (fields x)
def read (x : Current) (t : Tree R) := t.eval (truth x)
def input : Term := .var .input
def room : Term := .var .room
def stop : Term := .var .stop
def used : Term := .var .used
def data : Term := .var .work
def fast : Term := .var .fast
def imm (n : Nat) : Term := .lit n.toUInt64
def left := stop-used
def leading := data >>> 56
def eq (a b : Term) : Test := ⟨.eq,a,b⟩
def lt (a b : Term) : Test := ⟨.lt,a,b⟩
def le (a b : Term) : Test := ⟨.le,a,b⟩

@[simp] theorem leaf (x : Current) (v : R) : read x (.leaf v)=v := rfl
@[simp] theorem branch (x : Current) (t) (a b : Tree R) :
    read x (.branch t a b) = if truth x t then read x a else read x b := rfl
@[simp] theorem bind (x : Current) (d : Tree A) (f : A → Tree R) : read x (d.bind f) = read x (f (read x d)) :=
  Diagram.eval_bind ..
theorem eq_ (x : Current) (a b) : truth x (eq a b) ↔ (val x a).toNat = (val x b).toNat := by
  change (val x a == val x b) = true ↔ _; simp only [beq_iff_eq,UInt64.toNat_inj]
theorem lt_ (x : Current) (a b) : truth x (lt a b) ↔ (val x a).toNat < (val x b).toNat := by
  change decide (val x a < val x b) = true ↔ _; simp only [decide_eq_true_eq,UInt64.lt_iff_toNat_lt]
theorem le_ (x : Current) (a b) : truth x (le a b) ↔ (val x a).toNat ≤ (val x b).toNat := by
  change decide (val x a ≤ val x b) = true ↔ _; simp only [decide_eq_true_eq,UInt64.le_iff_toNat_le]
theorem numeral (x : Current) (n : Nat) : val x (OfNat.ofNat n)=n.toUInt64 := rfl
theorem nat (x : Current) (lt : n<2^64) : (val x (imm n)).toNat=n := UInt64.toNat_ofNat_of_lt' lt
theorem stop_ (x : Current) : (val x stop).toNat=x.p.limit :=
  UInt64.toNat_ofNat_of_lt' (show x.p.limit<2^64 by have := x.p.le; omega)
theorem used_ (x : Current) : (val x used).toNat=x.used :=
  UInt64.toNat_ofNat_of_lt' (show x.used<2^64 by have := x.p.le; have := x.le; omega)
theorem remaining (x : Current) : (val x left).toNat=x.left := by
  change (val x stop - val x used).toNat = _
  have h : val x used ≤ val x stop := UInt64.le_iff_toNat_le.mpr (by rw [used_,stop_]; exact x.le)
  rw [UInt64.toNat_sub_of_le _ _ h,used_,stop_]; rfl
theorem header (x : Current) : (val x leading).toNat = head x.f := by
  change (x.w >>> 56).toNat=_
  rw [Bytes.Lanes.first,UInt8.toNat_toUInt64]; rfl

def shifted (i : Nat) := data >>> imm (Endian.bits (7-i))
def second := shifted 1 &&& 255
def test (i lo hi : Nat) := if i=1 then le (second-imm lo) (imm hi-imm lo) else eq (shifted i &&& 192) 128

private theorem get (x : Current) (i : Nat) : val x (shifted i) = Endian.remaining x.w (7-i) := by
  have lt : 7-i<8 := by omega
  have bits := Endian.count lt
  have small : (Endian.bits (7-i)).toUInt64 < 64 := UInt64.lt_iff_toNat_lt.mpr (by
    rw [UInt64.toNat_ofNat_of_lt' (show Endian.bits (7-i)<2^64 by omega)]; exact bits)
  change (x.w >>> ((Endian.bits (7-i)).toUInt64 % 64)) = _
  rw [UInt64.mod_eq_of_lt small,Endian.high _ lt]
private theorem octet (x : Current) (i) : val x (shifted i) &&& 255 = (x.f i).toUInt64 := by
  rw [get,Endian.mask]; rfl
private theorem sum (x y z : UInt64) (ok : y.toNat ≤ z.toNat) :
    (x-y).toNat ≤ (z-y).toNat ↔ y.toNat ≤ x.toNat ∧ x.toNat ≤ z.toNat := by
  have a := x.toNat_lt; have b := y.toNat_lt; have c := z.toNat_lt
  rw [UInt64.toNat_sub,UInt64.toNat_sub]; omega

private theorem first_ (x : Current) :
    truth x (le (second-imm (low (head x.f))) (imm (high (head x.f))-imm (low (head x.f)))) ↔ validByte x.f 1 := by
  let a := low (head x.f)
  let b := high (head x.f)
  have bound : a ≤ b ∧ b ≤ 191 := (bounds _).2
  have raw₁ : a.toUInt64.toNat = a := UInt64.toNat_ofNat_of_lt' (show a < 2^64 by omega)
  have raw₂ : b.toUInt64.toNat = b := UInt64.toNat_ofNat_of_lt' (show b < 2^64 by omega)
  rw [le_]
  change (val x second-a.toUInt64).toNat ≤ (b.toUInt64-a.toUInt64).toNat ↔ _
  rw [sum _ _ _ (by rw [raw₁,raw₂]; exact bound.1),raw₁,raw₂]
  have v : val x second=(x.f 1).toUInt64 := octet x 1
  rw [v,UInt8.toNat_toUInt64]; rfl

set_option maxRecDepth 2048 in
private theorem mark (b : UInt8) : b.toUInt64 &&& 192 = 128 ↔ continuation b.toNat :=
  Bytes.Lanes.byByte (P := fun v => v.toUInt64 &&& 192 = 128 ↔ continuation v.toNat) (by decide +kernel) b

private theorem cont (x : Current) (i) : truth x (eq (shifted i &&& 192) 128) ↔ continuation (x.f i).toNat := by
  rw [eq_,UInt64.toNat_inj]
  change val x (shifted i) &&& 192 = 128 ↔ _
  have mask (v : UInt64) : v &&& 192 = (v &&& 255) &&& 192 := by rw [UInt64.and_assoc]; rfl
  rw [mask,octet,mark]

theorem tested (x : Current) (i) : truth x (test i (low (head x.f)) (high (head x.f))) ↔ validByte x.f i := by
  by_cases e : i=1
  · subst i; exact first_ x
  · simpa [test,validByte,e] using cont x i

end Vive.Core.Reference.Library.UTF8.Window
