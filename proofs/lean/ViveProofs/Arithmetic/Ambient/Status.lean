-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Unbounded
import ViveProofs.Arithmetic.Ambient.Result

/-!
# Floating status from exact results

Overflow follows the rounded exponent at unrestricted range.
Inexactness compares the exact magnitude with the final value after
subnormal spacing and saturation. An inexact tiny result raises
underflow. The five flags form an accumulating set. A caller's
previously set flag stays set through every ordinary return.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Floating

inductive Flag where
  | invalid | divideZero | overflow | underflow | inexact
  deriving DecidableEq, Repr

structure Flags where
  invalid : Bool := false
  divideZero : Bool := false
  overflow : Bool := false
  underflow : Bool := false
  inexact : Bool := false
  deriving DecidableEq, Repr

namespace Flags

def raised (set : Flags) : Flag → Bool
  | .invalid => set.invalid
  | .divideZero => set.divideZero
  | .overflow => set.overflow
  | .underflow => set.underflow
  | .inexact => set.inexact

def merge (a b : Flags) : Flags :=
  ⟨a.invalid || b.invalid, a.divideZero || b.divideZero, a.overflow || b.overflow,
    a.underflow || b.underflow, a.inexact || b.inexact⟩

theorem merge_iff (x y : Flags) (f : Flag) : (x.merge y).raised f ↔ x.raised f ∨ y.raised f := by
  cases f <;> simp [raised,merge]

theorem merge_empty (x : Flags) : x.merge {} = x := by simp [merge]
theorem empty_merge (x : Flags) : merge {} x = x := by simp [merge]

def Disjoint (x y : Flags) := ∀ f, ¬ (x.raised f ∧ y.raised f)

theorem disjoint_empty (x : Flags) : x.Disjoint {} := by
  intro f
  cases f <;> simp [raised]

end Flags

instance : Decidable (Same n d t m b u) := by unfold Same; infer_instance

def Preserved (n d : Nat) (t : Int) (value : Number) :=
  ∃ s m u, value = .finite s m u ∧ Same n d t m 1 u

def preserved (n d : Nat) (t : Int) : Number → Bool
  | .finite _ m u => decide (Same n d t m 1 u)
  | _ => false

theorem preserved_iff (x : Number) : preserved n d t x ↔ Preserved n d t x := by
  cases x with
  | finite s m u => cases s <;> simp [preserved,Preserved,and_assoc]
  | infinity | nan => simp [preserved,Preserved]

def rationalFlags (p : Precision) (how : Tininess) (dir : Direction) (s : Bool) (n d : Nat) (t : Int) : Flags :=
  let over := overflow p dir n d t
  let loss := !preserved n d t (decode p (round p dir s n d t))
  {overflow := over, underflow := loss && tiny p how dir n d t, inexact := over || loss}

theorem overflow_status (hd : 0 < d) :
    (rationalFlags p how dir s n d t).overflow ↔ Overflow p dir n d t := overflow_iff hd

theorem underflow_status (hd : 0 < d) : (rationalFlags p how dir s n d t).underflow ↔
    ¬Preserved n d t (decode p (round p dir s n d t)) ∧ Tiny p how dir n d t := by
  rw [← tiny_iff hd, ← preserved_iff]
  simp [rationalFlags]

theorem inexact_status (hd : 0 < d) : (rationalFlags p how dir s n d t).inexact ↔
    Overflow p dir n d t ∨ ¬Preserved n d t (decode p (round p dir s n d t)) := by
  rw [← overflow_iff hd, ← preserved_iff]
  simp [rationalFlags]

def exactFlags (p : Precision) (mode : Mode) (how : Tininess) : Exact → Flags
  | .rational s n d t => rationalFlags p how (modeDirection mode s) s n d t
  | .infinity .. | .invalid => {}

structure NumericStatus (f : Flags) : Prop where
  overflow : f.overflow → f.inexact
  underflow : f.underflow → f.inexact
  disjoint : f.overflow → ¬ f.underflow

theorem status (valid : (x : Exact).valid) : NumericStatus (exactFlags p mode how x) := by
  cases x with
  | infinity | invalid => constructor <;> simp [exactFlags]
  | rational s n d t =>
    simp only [exactFlags]
    constructor
    · rw [overflow_status valid, inexact_status valid]
      exact Or.inl
    · rw [underflow_status valid, inexact_status valid]
      exact fun a => Or.inr a.1
    · rw [overflow_status valid, underflow_status valid]
      exact fun over low => tiny_overflow valid low.2 over

end ViveProofs.Arithmetic.Ambient
