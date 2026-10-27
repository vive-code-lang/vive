import Lean.Elab.Tactic.Omega

namespace Vive.Std.BTreeRange

/-- Ranks in the sorted stream. Traversal maintains the current first/last
    resident slots and advances the chosen spine without mutating the tree. -/
inductive State where
  | empty | live (first last : Nat)
  deriving DecidableEq, Repr

def State.contains : State → Nat → Prop
  | .empty, _ => False
  | .live a b, k => a ≤ k ∧ k ≤ b

def State.size : State → Nat
  | .empty => 0
  | .live a b => b-a+1

def step (id : Nat → Nat) (back : Bool) : State → Option (Nat × State)
  | .empty => none
  | .live a b =>
    let value := if back then b else a
    some (value, if id a = id b then .empty else if back then .live a (b-1) else .live (a+1) b)

/-- Distinct live ranks have distinct stable slots. Equality of the handles is
    therefore sufficient to consume the final item exactly once. -/
theorem step_exact (id : Nat → Nat) (unique : ∀ {i j}, id i = id j → i = j)
    (valid : a ≤ b) :
    ∃ value next, step id back (.live a b) = some (value,next) ∧
      (State.live a b).contains value ∧ next.size+1 = (State.live a b).size ∧
      ∀ k, next.contains k ↔ (State.live a b).contains k ∧ k ≠ value := by
  by_cases same : id a = id b
  · have eq := unique same
    subst b
    cases back <;> refine ⟨a,.empty,by simp [step],by simp [State.contains],by simp [State.size],?_⟩ <;>
      intro k <;> constructor
    all_goals first
      | exact fun h => False.elim h
      | rintro ⟨⟨lo,hi⟩,ne⟩; exact ne (Nat.le_antisymm hi lo)
  · have distinct : a ≠ b := fun arm => same (congrArg id arm)
    cases back
    · refine ⟨a,.live (a+1) b,by simp [step,same],by simp [State.contains,valid],?_,?_⟩
      · simp only [State.size]; omega
      · intro k; simp only [State.contains]; omega
    · refine ⟨b,.live a (b-1),by simp [step,same],by simp [State.contains,valid],?_,?_⟩
      · simp only [State.size]; omega
      · intro k; simp only [State.contains]; omega

theorem fused (id : Nat → Nat) (back : Bool) : step id back .empty = none := rfl

/-- A live slot index is below the UInt64 capacity, so its one-based handle
    cannot wrap into the zero exhaustion marker. -/
theorem handle_nonzero (slot cap : UInt64) (inside : slot < cap) : slot + 1 ≠ 0 := by
  have h := UInt64.lt_iff_toNat_lt.mp inside
  have capFits := cap.toNat_lt
  intro zero
  have wrapped := congrArg UInt64.toNat zero
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simp; omega)] at wrapped
  simp at wrapped

end Vive.Std.BTreeRange
