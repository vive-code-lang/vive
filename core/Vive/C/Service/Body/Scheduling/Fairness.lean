-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Selectors

/-!
# Fairness of the native selector

A recurrent selector eventually visits each residue class at each
finite depth. The stock schedule visits it within one period from
every starting tick.
-/
namespace Vive.C.Service.Body.Scheduling


def Recurrent (ticks : Nat → Nat) :=
  ∀ depth i lane, ∃ d, ticks (i+d) % 2^depth = lane % 2^depth

def Prompt (ticks : Nat → Nat) :=
  ∀ depth i lane, ∃ d, d < 2^depth ∧ ticks (i+d) % 2^depth = lane % 2^depth

theorem Prompt.recurrent (fair : Prompt ticks) : Recurrent ticks := by
  intro depth i lane
  obtain ⟨d,_,hit⟩ := fair depth i lane
  exact ⟨d,hit⟩

theorem Recurrent.hits (fair : Recurrent ticks) (depth i lane : Nat) :
    ∃ d, (Prompt ticks → d < 2^depth) ∧ ticks (i+d) % 2^depth = lane % 2^depth := by
  by_cases frequent : Prompt ticks
  · obtain ⟨d,bound,hit⟩ := frequent depth i lane
    exact ⟨d,fun _ => bound,hit⟩
  · obtain ⟨d,hit⟩ := fair depth i lane
    exact ⟨d,fun h => (frequent h).elim,hit⟩

private theorem next_lane (pos : 0 < width) (i lane : Nat) :
    ∃ d, d < width ∧ (i+d) % width = lane % width := by
  let k := if lane%width < i%width then i/width+1 else i/width
  let at_ := lane%width + width*k
  have score := Nat.mod_lt lane pos
  have begin_ := Nat.mod_lt i pos
  have total := Nat.mod_add_div i width
  have bounds : i ≤ at_ ∧ at_ < i + width := by
    dsimp only [at_,k]
    split <;> try simp only [Nat.mul_succ]
    all_goals omega
  refine ⟨at_-i,by omega,?_⟩
  rw [show i+(at_-i) = at_ by omega]
  simp [at_,Nat.add_mod]

theorem stock_prompt : Prompt id := fun _ i lane => next_lane (Nat.pow_pos (by decide)) i lane

end Vive.C.Service.Body.Scheduling
