-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Propagation
import ViveProofs.Cost.Propagation

/-! Quantitative work of inferring the Core contexts in one procedure.
    The bound counts `issue` calls on the actual sparse solver and
    the successor demands it creates. A windowed call can have three
    demands: success, refusal after entering the callee, and refusal
    before transferring the arguments. -/
namespace ViveProofs.Cost.Typing

open Vive.Core Vive.Core.Typing

/-- At a site each of `s` slots has rank at most `s+2`. The other
    two units account for the unreached state and the vacancy fact. -/
def height (s : Nat) := s * (s+2) + 2

def budget (n s : Nat) := max 1 (n * height s)

private theorem arity (g : Env) : Propagation.Arity (Flow.rules g) 3 := by
  intro pc x ins
  cases ins with
  | fault | ret _ => exact Nat.zero_le _
  | jump _ => exact (by decide : 1 ≤ 3)
  | step op y n =>
    change (((y,advance g x op true) ::
      (if refuses g pc x op then [(n,advance g x op false)] else [])) ++
      (if preflight op then [(n,x)] else [])).length ≤ 3
    split <;> split <;> simp

private theorem initial (g : Env) : (Flow.rules g).domain.le none (some (Flow.rules g).initial) := by
  change (entry g).size = g.slots.size
  simp [entry]

private theorem width {g : Env} {a b : Flow.Table} {pc : Nat}
    (before : ∀ (i : Nat) (s : Point), a[i]? = some (some s) → s.frame.size = g.slots.size)
    (le : (Flow.tables g).le a b) (hit : b[pc]? = some (some t)) :
    t.frame.size = g.slots.size := by
  obtain ⟨size,same⟩ := (Vive.Analysis.Domain.arrays_iff _).mp le
  have h : pc < a.size := by rw [size]; exact (Array.getElem?_eq_some_iff.mp hit).1
  specialize same pc _ _ (getElem?_pos _ pc h) hit
  cases found : a[pc] with
  | none => rw [found] at same; exact same
  | some s =>
    rw [found] at same
    exact (Context.width same).symm.trans (before pc s (by simp [h,found]))

private theorem width_start (g : Env) (code : Array Instr) (pc : Nat) (s : Point)
    (hit : (Flow.start g code)[pc]? = some (some s)) : s.frame.size = g.slots.size := by
  simp [Flow.start,Vive.Analysis.Propagation.start,Array.getElem?_setIfInBounds,
    Array.getElem?_replicate] at hit
  split at hit <;> (try split at hit) <;> simp_all
  rw [← hit]
  simp [Flow.rules,entry]

/-- On success or rejection, the compiler's frame-inference loop
    issues at most `max 1 (n * (s*(s+2)+2))` sites, counting every
    revisit. The total number of demands offered to merges is at most
    three times that value. Each batch uses an `n`-cell table, with
    `s` slots per reached cell. The costs of a slot comparison,
    a local transfer and a merge depend on their own inputs. -/
theorem infer_cost (g : Env) (code : Array Instr) :
    ∃ ws, Propagation.Trace (Flow.rules g) code (Propagation.first (Flow.rules g) code) ws
        (Propagation.answer (Flow.infer g code)) ∧
      Propagation.Bounded (Flow.rules g) code ws (budget code.size g.slots.size) 3 ∧
      ∀ w ∈ ws, ∀ (pc : Nat) s, w.table[pc]? = some (some s) → s.frame.size = g.slots.size := by
  have cost : Propagation.potential (Flow.rules g) code.size ≤ budget code.size g.slots.size :=
    Propagation.potential_le (initial g) _
  obtain ⟨ws,run,limits⟩ := Propagation.bounded (code := code) (arity g) cost
  exact ⟨ws,run,limits,fun w hw _ _ hit => width (width_start g code) (run.includes w hw) hit⟩

end ViveProofs.Cost.Typing
