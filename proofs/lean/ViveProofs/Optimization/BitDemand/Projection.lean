-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Alignment
import ViveProofs.Renderer.ByteAccess.Demand.Payload

/-! Each selected load clears the omitted logical octets. The displacement and shift identify the original lane in either byte order. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open Vive.Core.BitDemand (Footprint)
open Vive.Core.BitDemand.Flow (fits)
open Renderer.ByteAccess (payload)
open Renderer.ByteAccess.Demand (octet octet_and shifted eq_of_octets value_past Window)

def retained (f : Footprint) := (f.layout.maxValue <<< f.shift.toUInt64) ||| ~~~f.logical.maxValue

def project (f : Footprint) (w : UInt64) := w &&& retained f

theorem window (ok : fits l mask f) : Window l mask f (f.shift/8) :=
  ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,fun h => ok.2.2.2.2.2 _ (List.mem_range.mpr h)⟩

private theorem octetOr (a b : UInt64) : octet (a ||| b) i = (octet a i ||| octet b i) := by
  rw [octet,UInt64.shiftRight_or,UInt64.toUInt8_or]; rfl

private theorem lower (l : ByteLayout) (hi : i < 8) : octet l.maxValue i = if i < l.bytes then -1 else 0 := by
  have h : ∀ j : Fin 8, octet l.maxValue j = if j.val < l.bytes then -1 else 0 := by cases l <;> decide
  exact h ⟨i,hi⟩

private theorem upper (l : ByteLayout) (hi : i < 8) : octet (~~~l.maxValue) i = if i < l.bytes then 0 else -1 := by
  have h : ∀ j : Fin 8, octet (~~~l.maxValue) j = if j.val < l.bytes then 0 else -1 := by cases l <;> decide
  exact h ⟨i,hi⟩

private theorem lowerShift (w : Window l mask f b) (hi : i < 8) :
    octet (f.layout.maxValue <<< f.shift.toUInt64) i = if b ≤ i ∧ i < b+f.layout.bytes then -1 else 0 := by
  rw [w.shift,shifted _ w.width hi,lower _ (show i-b < 8 by omega)]
  split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

theorem lanes (w : Window l mask f b) (hi : i < 8) :
    octet (retained f) i = if i < l.bytes ∧ ¬ (b ≤ i ∧ i < b+f.layout.bytes) then 0 else -1 := by
  rw [retained,octetOr,lowerShift w hi,w.logical,upper _ hi]
  by_cases h : b ≤ i ∧ i < b+f.layout.bytes <;> by_cases in_ : i < l.bytes <;> simp [h,in_]

theorem observes (w : Window l mask f b) : Within mask (retained f) := by
  apply eq_of_octets
  intro i hi
  rw [octet_and,lanes w hi]
  split
  · rename_i cut
    have zero : octet mask i = 0 := by
      by_cases h : octet mask i = 0
      · exact h
      · exact (cut.2 (w.covers cut.1 h)).elim
    simp [zero]
  · exact UInt8.and_neg_one

theorem projected (w : Window l mask f b) (v : UInt64) : Agrees mask v (project f v) := by
  have hit := observes w
  unfold Agrees project
  rw [UInt64.and_assoc,UInt64.and_comm (retained f) mask,hit]

private theorem fullMask (l : ByteLayout) : retained (.full l) = all := by cases l <;> decide

@[simp] theorem identity (l : ByteLayout) (value : UInt64) : project (.full l) value = value := by
  rw [project,fullMask]; exact UInt64.and_neg_one

/-- Relate the syntactic mask to the exact, smaller physical read. -/
theorem physical (w : Window l mask f b) (view : Reference.ByteView) (m : Reference.Memory) (i : Nat) :
    project f (view.wordAt m i l) = payload view m i f := by
  apply eq_of_octets
  intro j hi
  rw [project,octet_and,lanes w hi,w.octet _ _ _ hi]
  by_cases yes : b ≤ j ∧ j < b+f.layout.bytes
  · simp [yes]
  · by_cases inside : j < l.bytes
    · simp [inside,yes]
    · simp [inside,yes,value_past view m i l hi (Nat.le_of_not_gt inside)]

end ViveProofs.Optimization.BitDemand
