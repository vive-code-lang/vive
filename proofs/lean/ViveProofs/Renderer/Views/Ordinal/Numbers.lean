-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Ordinal.Formula
import Vive.Core.Optimize.Elision.Reference

/-! Induction values as mathematical integers. An internal update
    may wrap. An observed address or test becomes exact when the
    parsed guard places its mathematical value in the word range. -/
namespace ViveProofs.Renderer.Views.Ordinal
open Vive.Core Reference Native.ViewC.Ordinal

open Optimizer.Elision (values Variable Form)

def number (v : Lane) (s : Slots) (i : Nat) := v.first.eval (values s) + (i:Int)*v.step

@[simp] theorem constant (k : Int) : number (.constant k) s i = k := by simp [number,Lane.constant]

@[simp] theorem plus (x y : Lane) (k : Int) : number (x.add y k) s i = number x s i + k * number y s i := by
  simp only [number,Lane.add,Form.eval_plus,Int.mul_add,← Int.mul_assoc]
  rw [Int.mul_comm k (i:Int)]
  omega

@[simp] theorem next (x : Lane) : number x.next s i = number x s (i+1) := by
  rw [Lane.next,plus,constant]
  simp only [number,Int.natCast_add,Int.natCast_one,Int.add_mul]
  omega

def Same (a b : Int) := a % (2^64) = b % (2^64)

theorem shift (x k : UInt64) : x <<< (k % 64) = power k * x := by
  have small : k.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have bound : 2^(k.toNat%64) < 2^64 := Nat.pow_lt_pow_of_lt (by decide) small
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft,UInt64.toNat_mod,Nat.shiftLeft_eq,UInt64.toNat_mul,power,UInt64.toNat_ofNat_of_lt' bound]
  simp [Nat.mul_comm]

namespace Same

theorem signed (w : UInt64) : Same w.toNat w.toInt64.toInt := by
  change (w.toBitVec.toNat : Int) % 2^64 = w.toBitVec.toInt % 2^64
  unfold BitVec.toInt
  split <;> omega

theorem exact_ (eq : Same (x.toNat : Int) a) (lo : 0 ≤ a) (hi : a < 2^64) : (x : UInt64).toNat = a.toNat := by
  have := UInt64.toNat_lt x
  unfold Same at eq
  omega

variable {x y : UInt64}

theorem add (a : Same x.toNat p) (b : Same y.toNat q) : Same (x+y).toNat (p+q) := by
  rw [UInt64.toNat_add]
  unfold Same at *
  omega

theorem sub (a : Same x.toNat p) (b : Same y.toNat q) : Same (x-y).toNat (p-q) := by
  rw [UInt64.toNat_sub]
  have := x.toNat_lt
  have := y.toNat_lt
  unfold Same at *
  omega

theorem scale (k : UInt64) (a : Same x.toNat p) : Same (k*x).toNat ((k.toNat:Int)*p) := by
  rw [UInt64.toNat_mul]
  unfold Same at *
  rw [Int.mul_emod (k.toNat:Int) p,←a,←Int.mul_emod]
  rw [← Int.natCast_mul]
  omega

end Same

def Describes (row : Frame) (start : Slots) (lap : Nat) (s : Slots) :=
  ∀ v x, (v,x) ∈ row → Same (values s v) (number x start lap)

theorem Describes.at_ (f : Describes row start lap s) (hit : row.lookup v = some x) :
    Same (values s v) (number x start lap) := by
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  apply f
  rw [eq]
  simp

theorem Describes.read (f : Describes row start lap s) (query : Native.ViewC.Ordinal.read row a = some x)
    (get : readArg s a = .ok val) : Same val.toNat (number x start lap) := by
  cases a with
  | lit k =>
    cases query
    cases get
    rw [constant]
    rfl
  | reg j =>
    simpa [values,Range.seen get] using f.at_ (show row.lookup (.word j) = some x from query)

theorem Describes.addend (f : Describes row start lap s) (query : Native.ViewC.Ordinal.addend row a subtract = some x)
    (get : readArg s a = .ok val) : Same val.toNat (number x start lap) := by
  cases a with
  | reg i => exact f.read (a := .reg i) query get
  | lit w =>
    cases query; cases get
    rw [constant]
    cases subtract
    · exact Same.signed _
    · simpa using (show Same (0:UInt64).toNat 0 from rfl).sub (Same.signed (-val))

end ViveProofs.Renderer.Views.Ordinal
