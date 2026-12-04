-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Shape
import ViveProofs.Renderer.Views.Region.Window

/-!
A translated stream starts at the resulting machine index and continues for the original number of iterations. The compressed division guard detects every wrap after that first index, even if the initial translation itself wrapped.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive.C.Views.Region
open Vive.IEEE.Ambient.Reduction (Translation track)
variable {start stop i j w size : UInt64}
variable (t : Option Translation) (vars : Nat → UInt64)

theorem track_add (i j : UInt64) : track t vars (i+j) = track t vars i + j := by
  cases t with
  | none => rfl
  | some k =>
    cases sign : k.minus <;> simp only [track,Option.elim,Translation.eval,sign,Bool.false_eq_true,↓reduceIte] <;>
      apply UInt64.toNat_inj.mp <;> simp only [UInt64.toNat_add,UInt64.toNat_sub] <;>
      have hi := UInt64.toNat_lt (vars k.origin) <;> omega

theorem travel (le : start ≤ i) :
    (track t vars i).toNat = ((track t vars start).toNat + (i.toNat-start.toNat)) % 2^64 := by
  have eq : i = start + (i-start) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add,UInt64.toNat_sub_of_le _ _ le]
    have sub := UInt64.le_iff_toNat_le.mp le
    have hi := UInt64.toNat_lt i
    omega
  conv => lhs; rw [eq]
  rw [track_add,UInt64.toNat_add,UInt64.toNat_sub_of_le _ _ le]

def endOf (start stop : UInt64) := (track t vars start).toNat + (stop.toNat - start.toNat)

private theorem norm {w prior last len : UInt64} (h : (Window.linear w).allows prior last len) : prior.toNat ≤ last.toNat := by
  simp only [Window.linear,Window.allows,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    UInt64.lt_iff_toNat_lt,UInt64.toNat_div,UInt64.toNat_one,Nat.div_one] at h
  omega

variable (pos : 0 < w.toNat)
include pos

theorem translated_iff : (Window.linear w).translated t vars start stop size ↔
    stop.toNat ≤ start.toNat ∨ endOf t vars start stop * w.toNat ≤ size.toNat := by
  unfold Window.translated
  split
  · rename_i enter
    have h := UInt64.lt_iff_toNat_lt.mp enter
    have le : start ≤ stop := UInt64.le_iff_toNat_le.mpr (by omega)
    have one : (1:UInt64) ≤ stop := UInt64.le_iff_toNat_le.mpr (by simp;omega)
    have enough : (1:UInt64) ≤ stop-start := UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_sub_of_le _ _ le];simp;omega)
    have prev : (stop-1).toNat = stop.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ one]; rfl
    let prior := stop-start-1
    let after := track t vars (stop-1)
    let first := track t vars start
    let total := first.toNat + prior.toNat
    have count : prior.toNat = stop.toNat - start.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ enough,UInt64.toNat_sub_of_le _ _ le];rfl
    have raw : after.toNat = total % 2^64 := by
      rw [travel t vars (start := start) (UInt64.le_iff_toNat_le.mpr (by omega)),prev]
      unfold total
      rw [count]
      congr 2
      omega
    have width : endOf t vars start stop = total+1 := by
      unfold endOf total first
      omega
    rw [width]
    change (Window.linear w).allows prior after size ↔ _
    have first_ := UInt64.toNat_lt first
    have earlier := UInt64.toNat_lt prior
    have hi := UInt64.toNat_lt size
    by_cases noWrap : total < 2^64
    · have exact_ : after.toNat = total := by rw [raw,Nat.mod_eq_of_lt noWrap]
      rw [allows_iff pos (by omega),exact_,Nat.succ_mul]
      omega
    · have impossible : (total+1)*w.toNat > size.toNat := by
        have b : total+1 ≤ (total+1)*w.toNat := by simpa using Nat.mul_le_mul_left (total+1) pos
        omega
      constructor
      · intro passed
        have back := norm passed
        omega
      · omega
  · rename_i none
    rw [UInt64.lt_iff_toNat_lt] at none
    exact iff_of_true rfl (.inl (by omega))

theorem trajectory (go : (Window.linear w).translated t vars start stop size) (from_ : start ≤ i) (lt : i < stop) :
    let x := track t vars i
    x.toNat = (track t vars start).toNat + (i.toNat-start.toNat) ∧
    (x*w).toNat = x.toNat*w.toNat ∧ x.toNat*w.toNat + w.toNat ≤ size.toNat ∧ (i+1).toNat = i.toNat+1 := by
  have left := UInt64.le_iff_toNat_le.mp from_
  have right := UInt64.lt_iff_toNat_lt.mp lt
  have count := ((translated_iff t vars pos).mp go).resolve_left (by omega)
  let z := (track t vars start).toNat + (i.toNat - start.toNat)
  have room : z+1 ≤ endOf t vars start stop := by unfold z endOf;omega
  have span := Nat.le_trans (Nat.mul_le_mul_right w.toNat room) count
  have index : z ≤ z*w.toNat := by simpa using Nat.mul_le_mul_left z pos
  rw [Nat.succ_mul] at span
  have len := UInt64.toNat_lt size
  have lim := UInt64.toNat_lt stop
  have raw : (track t vars i).toNat = z := by
    rw [travel t vars from_,Nat.mod_eq_of_lt (by omega)]
  refine ⟨raw,?_,?_,?_⟩
  · rw [UInt64.toNat_mul,raw,Nat.mod_eq_of_lt (by omega)]
  · rwa [raw]
  · rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]

end ViveProofs.Renderer.Views.Region
