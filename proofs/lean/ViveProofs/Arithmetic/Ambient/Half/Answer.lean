-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Half.Grid
import Vive.IEEE.Ambient.Half

/-!
# The numerical answer to a half cast

A widening operation preserves the finite value, including its
sign and subnormal input. A narrowing applies the selected rounding
mode to the magnitude and restores the sign. The answer relation
admits any quiet destination encoding for a NaN operand. Its
canonical representative is available for every input.
-/

namespace ViveProofs.Arithmetic.Ambient.Half

open Vive.IEEE.Ambient.Half (Cast)
open Binary16 (Single)
open Vive.IEEE (Precision)

def narrowMode (r : Mode) (x : Single) := modeDirection r (Floating.unpack .binary32 x).negative

def answer (r : Mode) : (c : Cast) → BitVec c.src → BitVec c.dst
  | .widen _, x => Binary16.wide .canonical x
  | .narrow _, x => narrow .binary32 (narrowMode r x) x

def nan : (c : Cast) → BitVec c.src → Prop
  | .widen _, x => Binary16.nan x
  | .narrow _, x => Binary16.bad .binary32 (Floating.unpack .binary32 x)

instance (op : Cast) (x : BitVec op.src) : Decidable (nan op x) := by
  cases op <;> unfold nan <;> infer_instance

def quiet : (c : Cast) → BitVec c.dst → Prop
  | .widen _, y => let v := Floating.unpack .binary32 y; v.exponent = 255 ∧ 2^22 ≤ v.fraction
  | .narrow _, y => let v := Binary16.fields y; v.exponent = 31 ∧ 512 ≤ v.fraction

instance (op : Cast) (v : BitVec op.dst) : Decidable (quiet op v) := by
  cases op <;> unfold quiet <;> infer_instance

def Answer (r : Mode) (c : Cast) (x : BitVec c.src) (v : BitVec c.dst) :=
  if nan c x then quiet c v else v = answer r c x

theorem quiet_answer (h : nan c x) : quiet c (answer r c x) := by
  cases c
  · change (Binary16.fields x).exponent = 31 ∧ (Binary16.fields x).fraction ≠ 0 at h
    simp [quiet,answer,Binary16.wide_fields,Binary16.extend,Binary16.exceptional,h.1,h.2]
  · change (Floating.unpack .binary32 x).exponent = Precision.binary32.special ∧ (Floating.unpack .binary32 x).fraction ≠ 0 at h
    simp only [quiet,answer,fields,rounded,if_pos h.1,if_neg h.2]
    exact ⟨rfl,Nat.le_refl _⟩

theorem answer_valid (c : Cast) (x : BitVec c.src) (r : Mode) : Answer r c x (answer r c x) := by
  unfold Answer
  split
  · exact quiet_answer (by assumption)
  · rfl

theorem unique_answer (valid : Answer r c x v) (normal : ¬nan c x) : v = answer r c x := by
  simpa only [Answer,if_neg normal] using valid

theorem quiet_nan (valid : Answer r c x v) (special : nan c x) : quiet c v := by
  simpa only [Answer,if_pos special] using valid

theorem widened (valid : Answer r (.widen policy) x v) (normal : ¬Binary16.nan x) :
    Vive.IEEE.decode .binary32 v = Binary16.expanded .canonical (Binary16.decoded x) := by
  rw [unique_answer valid normal]
  exact Binary16.wide_exact .canonical x

theorem narrowed (normal : ¬nan (.narrow policy) x) :
    Answer r (.narrow policy) x v ↔ Narrows .binary32 (narrowMode r x) (Floating.unpack .binary32 x) (Binary16.fields v) := by
  simp only [Answer,if_neg normal,answer]
  exact eq_comm.trans (narrow_iff ..)

theorem zero_widen (m : Mode) (sg : Bool) :
    answer m (.widen .strict) (BitVec.ofNat 16 (if sg then 0x8000 else 0)) =
      BitVec.ofNat 32 (if sg then 0x80000000 else 0) := by
  cases m <;> cases sg <;> decide

theorem zero_narrow (m : Mode) (sg : Bool) :
    answer m (.narrow .strict) (BitVec.ofNat 32 (if sg then 0x80000000 else 0)) =
      BitVec.ofNat 16 (if sg then 0x8000 else 0) := by
  cases m <;> cases sg <;> decide

end ViveProofs.Arithmetic.Ambient.Half
