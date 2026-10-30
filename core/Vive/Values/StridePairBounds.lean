import Vive.Values.Optimize.GuardedStrides

namespace Vive.Values.StridePairs

structure Point where
  left : Nat
  right : Nat
  deriving DecidableEq

structure Shape where
  leftWidth : Nat
  leftStep : Nat
  rightWidth : Nat
  rightStep : Nat
  leftStrict : Bool
  rightStrict : Bool

structure Turn where
  left : Bool
  endpoint : Nat
  deriving DecidableEq

def endpoint (x width : Nat) := (x + width) % UInt64.size
def before (strict : Bool) (x bound : Nat) : Prop := if strict then x < bound else x ≤ bound
instance (strict : Bool) (x bound : Nat) : Decidable (before strict x bound) := by
  unfold before; split <;> infer_instance

/-- The emitted trial takes the inclusive arm on a tie. The upper bound covers
    both cursors and every checked endpoint, including one formed by wrapping. -/
inductive Path (s : Shape) (high : Nat) : Point → List Turn → Point → Prop where
  | stop (atLeft : p.left ≤ high) (atRight : p.right ≤ high) : Path s high p [] p
  | left (first : p.left ≤ p.right) (pass : before s.leftStrict (endpoint p.left s.leftWidth) p.right)
      (fits : endpoint p.left s.leftWidth ≤ high)
      (next : Path s high ⟨p.left + s.leftStep, p.right⟩ rest finish) :
      Path s high p (⟨true, endpoint p.left s.leftWidth⟩ :: rest) finish
  | right (first : p.right < p.left) (pass : before s.rightStrict (endpoint p.right s.rightWidth) p.left)
      (fits : endpoint p.right s.rightWidth ≤ high)
      (next : Path s high ⟨p.left, p.right + s.rightStep⟩ rest finish) :
      Path s high p (⟨false, endpoint p.right s.rightWidth⟩ :: rest) finish

theorem Path.start_fits (path : Path s high p log finish) : p.left ≤ high ∧ p.right ≤ high := by
  induction path with
  | stop l r => exact ⟨l,r⟩
  | left _ _ _ _ ih => dsimp at ih; constructor <;> omega
  | right _ _ _ _ ih => dsimp at ih; constructor <;> omega

def visits (side : Bool) (log : List Turn) := (log.filter (fun t => t.left == side)).length

theorem Path.positions (path : Path s hi p log finish) :
    finish.left = p.left + visits true log * s.leftStep ∧
    finish.right = p.right + visits false log * s.rightStep := by
  induction path with
  | stop => simp [visits]
  | left _ _ _ _ ih => simpa [visits,List.filter_cons,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih
  | right _ _ _ _ ih => simpa [visits,List.filter_cons,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih

@[simp] theorem visits_append (s : Bool) (a b : List Turn) :
    visits s (a++b) = visits s a + visits s b := by simp [visits,List.filter_append]


end Vive.Values.StridePairs
