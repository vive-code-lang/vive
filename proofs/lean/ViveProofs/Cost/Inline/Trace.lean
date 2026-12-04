-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inline.Balance

/-! The production level reader completes in finitely many rounds on every input. Its trace bounds the active queue, emissions and number of rounds. -/
namespace ViveProofs.Cost.Inline

open Vive.Core Vive.Core.Check.Inline

/-- Each trace row records the frozen provider table and the exact
    pending array scanned at a single dependency level. -/
inductive Trace (rows : Array Record) : State rows.size → List (State rows.size) → State rows.size → Prop
  | stop (idle : s.pending.isEmpty) : Trace rows s [] s
  | level (some_ : ¬ s.pending.isEmpty) (tail : Trace rows (next rows s) rest out) : Trace rows s (s::rest) out

theorem Trace.result (run : Trace rows s hist out) : walk rows s = out := by
  induction run with
  | stop no => rw [walk,if_pos no]
  | level live _ ih => rw [walk,if_neg live]; exact ih

theorem terminates (rows : Array Record) (s : State rows.size) : ∃ hist, Trace rows s hist (walk rows s) := by
  rw [walk]
  split
  · exact ⟨[],.stop (by assumption)⟩
  obtain ⟨_,r⟩ := terminates rows (next rows s)
  exact ⟨_,.level (by assumption) r⟩
termination_by measure rows s
decreasing_by exact decrease rows s (by assumption)

def emissions (rows : Array Record) (hist : List (State rows.size)) := Worklist.weight (fun s=>(batch rows s).ready.size) hist

private theorem Trace.empty (run : Trace rows s hist out) (h : s.pending.isEmpty) : hist = [] := by
  cases run <;> first | rfl | contradiction

structure Space (rows : Array Record) (hist : List (State rows.size)) (out : State rows.size) (count : Nat) : Prop where
  issued : emissions rows hist + mass rows out ≤ count
  depth : hist.length ≤ count
  queue : ∀ s ∈ hist, mass rows s ≤ count

theorem Trace.space (run : Trace rows s hist out) : Space rows hist out (mass rows s) := by
  induction run with
  | stop _ => exact ⟨by simp [emissions],Nat.zero_le _,by simp⟩
  | @level s rest out live tail ih =>
    obtain ⟨sent,depth,queue⟩ := ih
    have spent := balance rows s
    refine ⟨?_,?_,List.forall_mem_cons.mpr ⟨Nat.le_refl _,fun x h=>Nat.le_trans (queue x h) (by omega)⟩⟩
    · change (batch rows s).ready.size + emissions rows rest + mass rows out ≤ mass rows s
      omega
    by_cases none_ : (batch rows s).ready.size = 0
    · have positive : s.pending.size ≠ 0 := fun h=>live (by simp [Array.size_eq_zero_iff.mp h])
      rw [tail.empty (idle rows s none_)]
      change 1 ≤ s.pending.size + _
      omega
    simp only [List.length_cons]
    omega

def attempts {n : Nat} (hist : List (State n)) := hist.flatMap fun s=>s.pending.toList

def report (rs : List Record) (out : State rs.toArray.size) : Result (Array Nat) :=
  if out.known.size = rs.length then .ok out.rank
  else .error s!"cyclic record layout: {String.intercalate ", " ((rs.filter fun r=> !out.known.contains r.name).map (·.name))}"

theorem Trace.levels {rs : List Record} {out : State rs.toArray.size} {hist : List (State rs.toArray.size)} (run : Trace rs.toArray (initial rs.toArray.size) hist out) :
    Check.Inline.levels rs = report rs out := by
  simp only [Check.Inline.levels,run.result,report,beq_iff_eq,List.size_toArray]
  split <;> rfl

end ViveProofs.Cost.Inline
