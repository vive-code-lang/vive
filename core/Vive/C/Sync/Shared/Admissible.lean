-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Shared.Transition

/-! The domain of defined native requests is decidable from the observed cell. Validity is local at the targeted key. The allocator and the actor must supply the handle or lock permission that the operation uses. -/
namespace Vive.C.Sync.Shared

def allowed (h : Heap α) : Request α → Bool
  | .create _ none _ => true
  | .create _ (some k) _ => (h k).isNone && k != 0
  | .retain k => (h k).any (fun c => decide (c.count.toNat+1 < 2^64))
  | .release k => (h k).any (fun c => c.count != 0 && decide (c.count = 1 → c.owner = none))
  | .close k read_ => (h k).any (fun c => decide (read_.getD c.count = 0 → c.count = 0))
  | .lock k .. => (h k).any (·.count != 0)
  | .unlock k id _ => (h k).any (·.owner == some id)

private theorem includes {p : α → Bool} {item : Option α} (yes : item.any p) : ∃ x, item = some x ∧ p x := by
  cases item
  · cases yes
  · exact ⟨_,rfl,yes⟩

theorem allowed_iff : allowed h q ↔ Ready h q := by
  constructor
  · intro ok
    cases q
    case create v alloc init =>
      cases alloc
      · exact .denied
      · simp [allowed] at ok
        exact .fresh ok.1 ok.2
    all_goals
      simp only [allowed] at ok
      obtain ⟨_,at_,cmd⟩ := includes ok
      simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at cmd
      first
      | exact .close at_ cmd
      | exact .retain at_ cmd
      | exact .release at_ cmd.1 cmd.2
      | exact .lock at_ cmd
      | exact .unlock at_ cmd
  · intro yes
    cases yes <;> simp [allowed, *]
    all_goals exact Decidable.imp_iff_not_or.mp (by assumption)

instance : Decidable (Ready h q) := decidable_of_iff _ allowed_iff

end Vive.C.Sync.Shared
