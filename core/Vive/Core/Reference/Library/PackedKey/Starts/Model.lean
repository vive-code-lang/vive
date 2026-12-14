-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Element.Model

/-! Prefix membership ignores every byte outside the shorter extent,
    including arbitrary padding in its final packet. -/
namespace Vive.Core.Reference.Library.PackedKey.Starts
open Bytes.Lanes Adapter

def cut (a b : UInt64) (n : Nat) := (a ^^^ b) >>> (Endian.bits (8-n)).toUInt64

theorem leading (a b : UInt64) (nz : 0<n) (small : n≤8) :
    cut a b n=0 ↔ ∀ i<n,bytes a i=bytes b i := by
  have w : 8-n<8 := by omega
  constructor
  · intro h i lo
    have q := congrArg (lane · (n-1-i)) h
    simp only [cut,right _ w,bxor,zeroAt,UInt8.xor_eq_zero_iff] at q
    rw [show n-1-i+(8-n)=7-i by omega] at q
    exact q
  · intro h
    apply equal;intro i lo
    rw [cut,right _ w,zeroAt]
    by_cases j : i<n
    · rw [bxor,UInt8.xor_eq_zero_iff]
      have q := h (n-1-i) (by omega)
      change lane a (7-(n-1-i))=lane b (7-(n-1-i)) at q
      rw [show 7-(n-1-i)=i+(8-n) by omega] at q
      exact q
    · exact outside _ (by omega)

structure Input where
  key : Key
  needle : Key
  sized : key.sized
  sizedNeedle : needle.sized
  policy : RunPolicy
  mem : Memory

namespace Input
variable (x : Input)

def n := x.needle.size.toNat
def count := x.n/8
def rem := x.n%8
def a (i : Nat) := x.key.data.cells[i]!
def b (i : Nat) := x.needle.data.cells[i]!
def fits := x.n≤x.key.size.toNat
instance : Decidable x.fits := inferInstanceAs (Decidable (_≤_))
def prior (k : Nat) := ∀ i<k,x.key.octet i=x.needle.octet i
def found := decide x.fits && (List.range x.n).all fun i => x.key.octet i == x.needle.octet i
def reply := if x.found then 1 else (0 : UInt64)
def args (v : Option Value) := #[some (ContentKey.view x.key),some (ContentKey.view x.needle),v]
def spec : Call := ⟨x.args none,x.mem,x.policy,x.count,true,x.args (word x.reply),x.mem⟩
theorem holds : x.found ↔ x.fits ∧ x.prior x.n := by
  simp [found,prior,List.all_eq_true]

theorem valid (h : x.fits) (lt : 8*i<x.n) :
    i<x.key.data.cells.size ∧ i<x.needle.data.cells.size := by
  rw [x.sized,x.sizedNeedle];unfold extent;unfold fits n at h;unfold n at lt;omega

private theorem octet (u : Key) (lt : j<8) :
    u.octet (8*i+j)=bytes u.data.cells[i]! j := by
  rw [Key.octet,show (8*i+j)/8=i by omega,show (8*i+j)%8=j by omega]

theorem stripe (seen : x.prior (8*i)) (fits_ : k≤8) :
    x.prior (8*i+k) ↔ ∀ j<k,bytes (x.a i) j=bytes (x.b i) j := by
  constructor
  · intro h j lt
    have eq := h (8*i+j) (by omega)
    rw [octet _ (by omega),octet _ (by omega)] at eq
    exact eq
  · intro h m lt
    by_cases early : m<8*i
    · exact seen m early
    · have d : m-8*i<k := by omega
      rw [show m=8*i+(m-8*i) by omega,octet _ (by omega),octet _ (by omega)]
      exact h _ d

theorem packet (seen : x.prior (8*i)) :
    x.prior (8*(i+1)) ↔ x.a i=x.b i := by
  rw [show 8*(i+1)=8*i+8 by omega,x.stripe seen (Nat.le_refl 8)]
  constructor
  · intro h
    apply equal;intro j lt
    have eq := h (7-j) (by omega)
    change lane _ (7-(7-j))=lane _ (7-(7-j)) at eq
    rwa [show 7-(7-j)=j by omega] at eq
  · intro h;rw [h];exact fun _ _=>rfl

theorem tail (ok : x.fits) (seen : x.prior (8*x.count)) :
    x.found ↔ x.rem=0 ∨ cut (x.a x.count) (x.b x.count) x.rem=0 := by
  have size : x.n=8*x.count+x.rem := by unfold count rem;omega
  have le : x.rem<8 := Nat.mod_lt _ (by decide)
  rw [x.holds,and_iff_right ok,size]
  by_cases h : x.rem=0
  · simp [h,seen]
  · rw [x.stripe seen (by omega),leading _ _ (by omega) (by omega)];simp [h]

theorem fail (lt : i<x.count) (seen : x.prior (8*i)) (ne : x.a i≠x.b i) : x.reply=0 := by
  unfold reply
  rw [if_neg]
  intro yes
  have eq := (x.holds.mp yes).2
  apply ne;apply (x.packet seen).mp
  intro j small;exact eq j (by unfold count at lt;omega)
end Input
end Vive.Core.Reference.Library.PackedKey.Starts
