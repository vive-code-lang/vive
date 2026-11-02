-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Comparison

namespace Vive.Analysis

/-- A must-fact about two unsigned values: left + gap ≤ right, in mathematical
    integers. A known zero proves order; unknown admits no access. -/
structure Distance where
  private mk ::
  /-- Zero is unknown. Positive values encode the guaranteed gap plus one,
      keeping ordinary facts immediate in the native compiler. -/
  private code : Nat
  deriving DecidableEq, Inhabited

namespace Distance

def unknown : Distance := ⟨0⟩

def holds (d : Distance) (left right : Nat) := d.code = 0 ∨ left + d.code ≤ right + 1

def join (a b : Distance) : Distance := ⟨min a.code b.code⟩

def strengthen (a : Distance) (k : Nat) : Distance := ⟨max a.code (k+1)⟩

def consume (a : Distance) (k : Nat) : Distance := ⟨a.code-k⟩

def admits (a : Distance) (k : Nat) : Bool := k < a.code

variable {a b : Distance} {i j k n : Nat}

theorem join_right (h : b.holds i n) : (a.join b).holds i n := by
  simp only [join,holds] at *; omega

theorem strengthen_sound (h : a.holds i n) (bound : i+k ≤ n) :
    (a.strengthen k).holds i n := by
  simp only [strengthen,holds] at *; omega

/-- Unsigned addition may wrap. Its result is at most the mathematical sum. -/
theorem consume_sound (h : a.holds i n) (advanced : j ≤ i+k) :
    (a.consume k).holds j n := by
  simp only [consume,holds] at *; omega

theorem admits_sound (h : a.holds i n) (admitted : a.admits k = true) : i+k ≤ n := by
  simp only [admits,holds,decide_eq_true_eq] at *; omega

/-- Refine the distance with an unsigned comparison on this CFG edge. -/
def assume (d : Distance) : Core.IR.WordRelation → Distance
  | .less => d.strengthen 1
  | .atMost | .equal => d.strengthen 0
  | .different => if d.admits 0 then d.strengthen 1 else d
  | .greater | .atLeast => d

theorem assume_sound {r : Core.IR.WordRelation} (h : a.holds i n) (edge : r.holds i n) :
    (a.assume r).holds i n := by
  cases r <;> simp only [assume,Core.IR.WordRelation.holds] at *
  case equal => exact strengthen_sound h (by omega)
  case different =>
    split
    · have order := admits_sound h (by assumption : a.admits 0 = true)
      exact strengthen_sound h (by omega)
    · exact h
  case less => exact strengthen_sound h (by omega)
  case atMost => exact strengthen_sound h (by omega)
  all_goals exact h

end Distance
end Vive.Analysis
