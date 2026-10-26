import Std

namespace Vive.FFmpeg

/-- A nonempty Rice partition has N residuals. Rounding each folded residual
down, instead of rounding their sum, saves at most N−1 quotient bits. -/
theorem riceQuotientBounds (first : Nat) (rest : List Nat) (divisor : Nat) (hd : 0 < divisor) :
    ((first :: rest).map (· / divisor)).sum ≤ (first :: rest).sum / divisor ∧
    (first :: rest).sum / divisor ≤ ((first :: rest).map (· / divisor)).sum + rest.length := by
  induction rest generalizing first with
  | nil => simp
  | cons next tail ih =>
    have h := ih next
    simp only [List.map_cons, List.sum_cons, List.length_cons] at *
    rw [Nat.add_div (a := first) (b := next + tail.sum) hd]
    split <;> omega

/-- This is the bit interval used by the frame planner, including the identical
header, warm-up, unary-marker and k-bit remainder costs in both expressions. -/
theorem riceFrameSizeBounds (first : Nat) (rest : List Nat) (k overhead : Nat) :
    let upper := overhead + (first :: rest).sum / (2 ^ k)
    let exact := overhead + ((first :: rest).map (· / (2 ^ k))).sum
    upper - rest.length ≤ exact ∧ exact ≤ upper := by
  dsimp only
  have h := riceQuotientBounds first rest (2 ^ k) (Nat.pow_pos (by decide))
  omega

end Vive.FFmpeg
