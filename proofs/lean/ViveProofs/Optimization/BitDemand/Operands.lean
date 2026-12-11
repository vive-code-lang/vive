-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Carries
import ViveProofs.Optimization.BitDemand.Shifts

/-! The masks computed by the cached compiler transfer suffice to preserve every observed result bit. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open SSA.WordFacts (Known Matches)
open IR (Bin)
open Vive.Core.BitDemand (operands)
variable {u v a b x y m : UInt64}

def Both (known : Known) (a b : UInt64) := Matches known a ∧ Matches known b

private theorem treat (hit : bit m i) (free : ¬bit v i) : bit (m &&& ~~~v) i := by
  simp [hit,inside hit,free]

private theorem andMask (ka : Both left a x) (kb : Both right b y)
    (lhs : Agrees (m &&& ~~~right.zeros) a x) (rhs : Agrees (m &&& ~~~left.zeros) b y) :
    Agrees m (a &&& b) (x &&& y) := by
  apply agrees
  intro i hit
  by_cases l : bit left.zeros i
  · simp [ka.1.bits.clear _ l,ka.2.bits.clear _ l]
  by_cases r : bit right.zeros i
  · simp [kb.1.bits.clear _ r,kb.2.bits.clear _ r]
  simp [lhs.at (treat hit r),rhs.at (treat hit l)]

private theorem orMask (ka : Both left a x) (kb : Both right b y)
    (lhs : Agrees (m &&& ~~~right.ones) a x) (rhs : Agrees (m &&& ~~~left.ones) b y) :
    Agrees m (a ||| b) (x ||| y) := by
  apply agrees
  intro i hit
  by_cases l : bit left.ones i
  · simp [ka.1.bits.set _ l,ka.2.bits.set _ l]
  by_cases r : bit right.ones i
  · simp [kb.1.bits.set _ r,kb.2.bits.set _ r]
  simp [lhs.at (treat hit r),rhs.at (treat hit l)]

private theorem xorMask (lhs : Agrees m a x) (rhs : Agrees m b y) : Agrees m (a ^^^ b) (x ^^^ y) := by
  apply agrees
  intro i hit
  simp [lhs.at hit,rhs.at hit]

def needed (f : Bin) (m : UInt64) (a b : Known) := Id.run (operands (fun _ v => pure v) f a b m)

def Sufficient (f : Bin) (m a b x y : UInt64) (input : UInt64 × UInt64) :=
  Agrees input.1 a x → Agrees input.2 b y → Agrees m (f.eval a b) (f.eval x y)

private theorem everything : Sufficient f m a b x y (all,all) := by
  intro h j
  rw [complete.mp h,complete.mp j]
  exact .refl

theorem sufficient (ka : Both left a x) (kb : Both right b y) :
    Sufficient f m a b x y (needed f m left right) := by
  cases f
  case add => exact Agrees.add
  case sub => exact Agrees.sub
  case mul => exact Agrees.mul
  case band => exact andMask ka kb
  case bor => exact orMask ka kb
  case xor => exact xorMask
  case shl => exact Agrees.shiftLeft kb.1
  case shr => exact Agrees.shiftRight kb.1
  all_goals exact everything

variable (facts : α → α → StateM σ Known) (s : σ) (f : Bin) (i j : α)

theorem cached : (operands facts f i j m s).1 = needed f m (facts j i (facts i j s).2).1 (facts i j s).1 := by
  cases f <;> rfl

theorem operands_sound (kb : Both (facts i j s).1 b y) (ka : Both (facts j i (facts i j s).2).1 a x) :
    Sufficient f m a b x y (operands facts f i j m s).1 := by
  rw [cached]
  exact sufficient ka kb

end ViveProofs.Optimization.BitDemand
