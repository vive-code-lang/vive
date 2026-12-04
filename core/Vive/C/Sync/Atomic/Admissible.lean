-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Atomic.Lifetime

/-! Decide the domain of defined handle operations locally at the requested allocation. The native response interpreter uses this domain when modeling mixed host calls. -/
namespace Vive.C.Sync.Atomic

def allowed (h : Heap) : Request → Bool
  | .create _ none => true
  | .create _ (some k) => (h k).isNone && k != 0
  | .clone k => (h k).any (fun c => decide (c.refs.toNat+1 < 2^64))
  | .release k | .load k | .store k _ | .modify k .. | .compare k .. => (h k).isSome

theorem allowed_iff : allowed h q ↔ Ready h q := by
  constructor
  · intro ok
    cases q
    case create v alloc =>
      cases alloc
      · exact .declined
      · simp [allowed] at ok
        exact .create ok.1 ok.2
    case clone k =>
      cases got : h k <;> simp [allowed,got] at ok
      exact .clone got ok
    all_goals
      simp only [allowed] at ok
      obtain ⟨_,got⟩ := Option.isSome_iff_exists.mp ok
      constructor; exact got
  · intro yes
    cases yes <;> simp [allowed, *]

instance : Decidable (Ready h q) := decidable_of_iff _ allowed_iff

end Vive.C.Sync.Atomic
