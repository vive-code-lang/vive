-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Iteration.Capture
import ViveProofs.Renderer.Views.Ordinal.Numbers

/-! At each lap a private word is the residue of its signed
    mathematical lane. The unsigned increment advances that residue. -/
namespace ViveProofs.Renderer.Views.Iteration
open Vive Core Reference Native.ViewC.Ordinal Native.ViewC.Iteration
open Renderer.Views.Ordinal (Same number)

def residue (z : Int) := (z % (2^64)).toNat.toUInt64

theorem congruent (z : Int) : Same (residue z).toNat z := by
  unfold residue Same
  have small : (z % (2^64)).toNat < 2^64 := by omega
  rw [UInt64.toNat_ofNat_of_lt' small]
  omega

theorem equal {n : UInt64} (h : Same n.toNat z) : n = residue z := by
  have val := congruent z
  unfold Same at *
  have := n.toNat_lt
  have := (residue z).toNat_lt
  apply UInt64.toNat_inj.mp
  omega

def projected (x : Lane) (start : Slots) (lap : Nat) := residue (number x start lap)

def evaluated (start : Slots) (lap : Nat) : Native.ViewC.Iteration.Field → UInt64
  | .affine x => projected x start lap
  | .binary op a b => op.eval (evaluated start lap a) (evaluated start lap b)

def fields (memos : List Native.ViewC.Iteration.Field) (start : Slots) (lap : Nat) := memos.map (evaluated start lap)
def frame (memos : List Native.ViewC.Iteration.Field) (start : Slots) (lap : Nat) (count : UInt64) := lap.toUInt64 :: count :: fields memos start lap

private theorem increased (x : Lane) (step : UInt64) (eq : x.step = step.toInt64.toInt) :
    projected x s i + step = projected x s (i+1) := by
  have delta : Same step.toNat x.step := by
    unfold Same
    rw [eq]
    change (step.toBitVec.toNat : Int) % 2^64 = step.toBitVec.toInt % 2^64
    unfold BitVec.toInt
    split <;> omega
  apply equal
  rw [←Ordinal.next,Lane.next,Ordinal.plus,Ordinal.constant,Int.one_mul]
  exact (congruent (number x s i)).add delta

private theorem stable {field : Native.ViewC.Iteration.Field} (h : field.fixed) : evaluated s i field = evaluated s j field := by
  induction field with
  | affine x =>
    simp only [Native.ViewC.Iteration.Field.fixed,beq_iff_eq] at h
    simp [evaluated,projected,number,h]
  | binary op a b l r =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    simp only [evaluated,l x,r y]

theorem progresses {x y : Native.ViewC.Iteration.Field} (h : x.progress step = some y) :
    evaluated s 0 x = evaluated s 0 y ∧ evaluated s i y + step = evaluated s (i+1) y := by
  cases x with
  | affine x =>
    cases h
    exact ⟨by simp [evaluated,projected,number],increased _ step rfl⟩
  | binary op a b =>
    simp only [Native.ViewC.Iteration.Field.progress] at h
    split at h <;> try contradiction
    rename_i yes
    obtain ⟨z,still⟩ := Bool.and_eq_true_iff.mp yes
    cases h
    rw [beq_iff_eq.mp z,UInt64.add_zero]
    exact ⟨rfl,stable still⟩

/-- Adding the stride times the lap number to a fixed base gives the same word
    as incrementing the private cell after each lap. -/
theorem accumulated {x y : Native.ViewC.Iteration.Field} (fixed : x.fixed)
    (h : x.progress step = some y) :
    evaluated s i x + i.toUInt64 * step = evaluated s i y := by
  induction i with
  | zero => simpa using (progresses (s:=s) (i:=0) h).1
  | succ i ih =>
    rw [stable (j:=i) fixed, show (i+1).toUInt64 = i.toUInt64+1 from UInt64.ofNat_add ..,
      UInt64.add_mul,UInt64.one_mul,←UInt64.add_assoc,ih]
    exact (progresses h).2

theorem length (h : Declared vars xs ys) : xs.length = ys.length := by
  induction h <;> simp_all

private theorem updates (h : Declared vars xs ys) :
    (fields ys s i).zipWith (· + ·) (xs.map C.Views.Iteration.Memo.step) = fields ys s (i+1) := by
  induction h with
  | nil => rfl
  | next _ step _ ih =>
    simp only [fields,List.zipWith_cons_cons,List.map_cons]
    exact List.cons.injEq .. |>.mpr ⟨(progresses step).2,ih⟩

theorem increment (taken : Declared vars xs ys) :
    (frame ys s i k).zipWith (· + ·) (C.Views.Iteration.steps xs) = frame ys s (i+1) k := by
  have next : i.toUInt64 + 1 = (i+1).toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add,UInt64.toNat_ofNat]
  simp only [frame,C.Views.Iteration.steps,List.zipWith_cons_cons,next,UInt64.add_zero,updates taken]

end ViveProofs.Renderer.Views.Iteration
