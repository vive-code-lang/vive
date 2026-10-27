import Lean.Elab.Tactic.Omega

namespace Vive.Std.BTreeInto

/-- The smallest nonempty degree-five tree has one key at height one.
    Each further level has at least five children per non-root internal node. -/
def minEntries : Nat → Nat
  | 0 => 0
  | 1 => 1
  | h+2 => 5 * minEntries (h+1) + 4

private theorem enough_large (h : Nat) : 4*(h+2) ≤ minEntries (h+2) := by
  induction h with
  | zero => decide
  | succ h ih =>
    change 4*(h+1+2) ≤ 5*minEntries (h+2) + 4
    omega

/-- The existing link allocation is at least four words and at least the
    number of live entries. Each word pair represents one ancestor. -/
theorem both_spines_fit (reserved : 4 ≤ cap) (occupied : minEntries h ≤ cap) :
    2*h ≤ cap/2 ∧ cap/2 + 2*h ≤ cap := by
  have enough : 4*h ≤ cap := by
    cases h with
    | zero => omega
    | succ h => cases h with
      | zero => omega
      | succ h => exact Nat.le_trans (enough_large h) occupied
  omega

theorem disjoint_frames (reserved : 4 ≤ cap) (occupied : minEntries h ≤ cap)
    (first : i < 2*h) (last : j < 2*h) : i < cap/2+j ∧ cap/2+j < cap := by
  have halves := both_spines_fit reserved occupied
  omega

def remains (n front back k : Nat) : Prop := front ≤ k ∧ k < n-back
def nextRank (n front back : Nat) (reverse : Bool) := if reverse then n-(back+1) else front

/-- Unique resident slots plus the remaining count suffice to stop two
    independently advanced spines before either can transfer the same slot twice. -/
theorem transfer_exact (id : Nat → Nat) (unique : ∀ {a b}, id a = id b → a = b)
    (open_ : front+back < n) (reverse : Bool) :
    let chosen := nextRank n front back reverse
    remains n front back chosen ∧ ∀ k,
      remains n (if reverse then front else front+1) (if reverse then back+1 else back) k ↔
        remains n front back k ∧ id k ≠ id chosen := by
  have different : ∀ a b, id a ≠ id b ↔ a ≠ b :=
    fun a b => ⟨fun neq eq => neq (congrArg id eq), fun neq eq => neq (unique eq)⟩
  cases reverse <;> simp only [nextRank,remains,Bool.false_eq_true,if_false,if_true,different]
  all_goals constructor
  all_goals first | (intro k; constructor <;> intro passed <;> omega) | (constructor <;> omega)

theorem fused (done : front+back = n) : ¬ remains n front back k := by
  unfold remains
  omega

end Vive.Std.BTreeInto
