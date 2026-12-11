-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! A parser often needs only a few steps from a bound proportional to the
    remaining input. Delay the rest so an expression at the front of a large
    worker does not have to count all of the worker's remaining tokens. -/
namespace Vive.C

inductive Fuel where
  | done
  | more (next : Unit → Fuel)

namespace Fuel

def count : Nat → Fuel
  | 0 => .done
  | n+1 => .more (fun _ => count n)

def tokens (stride extra : Nat) (ts : List α) := count (stride * ts.length + extra)

/-- Spend a token only when the current group of steps runs out. -/
private def pending (stride : Nat) : Nat → List α → Fuel
  | 0, [] => .done
  | 0, _ :: rest => pending stride stride rest
  | n+1, ts => .more (fun _ => pending stride n ts)
termination_by extra ts => (ts.length,extra)

@[csimp] private theorem tokens_eq : @tokens = @pending := by
  funext _ stride extra ts
  unfold tokens
  induction extra, ts using pending.induct stride with
  | case1 => simp [pending,count]
  | case2 _ rest ih => rw [pending,← ih]; simp [Nat.mul_add]
  | case3 _ _ ih => rw [pending,Nat.add_succ,count,ih]

abbrev length (xs : List α) := tokens 1 0 xs

end Fuel
end Vive.C
