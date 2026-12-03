-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.VacantSuffix
import ViveProofs.Cost.Sites

/-! Work done by the vacancy analysis used during source admission. In
    the flat domain there are three kinds of cell: unreached, a known
    fact, and no common fact. Entry starts with no fact. -/
namespace ViveProofs.Cost.Vacancy

open Vive.Core
open Vive.Analysis
open Propagation (Trace first answer)

section
variable {α ι : Type} [DecidableEq α] {step : Flat.Transfer α ι} {code : Array ι}

/-- A trace with exactly the returned optional table. The bound counts
    queries on both successful and failing calls to the flat solver. -/
def Measured (step : Flat.Transfer α ι) (code : Array ι)
    (table : Option (Flat.Table α)) (arity : Nat) : Prop :=
  let g := Flat.rules step
  ∃ ws result, Trace g code (first g code) ws result ∧ result.toOption = table ∧
    Propagation.Bounded g code ws (2 * code.size - 1) arity ∧
    (Propagation.visits ws).count 0 = 1 ∧ ∀ pc, (Propagation.visits ws).count pc ≤ 2

private theorem flat_potential (nonempty : 0 < code.size) :
    Propagation.potential (Flat.rules step) code.size = 2 * code.size - 1 := by
  unfold Propagation.potential
  rw [if_neg (Nat.ne_of_gt nonempty)]
  change 1 + 0 + (code.size - 1) * 2 = _
  omega

theorem flat (arity : Propagation.Arity (Flat.rules step) k) (nonempty : 0 < code.size) :
    Measured step code (Flat.solve step code) k := by
  let g := Flat.rules step
  have lower : Propagation.Falls g.domain g.domain.rank :=
    fun h diff => (g.domain.growth h).resolve_left diff
  obtain ⟨ws,run,cap⟩ := Propagation.bounded (code := code) arity (Nat.le_of_eq (flat_potential nonempty))
  refine ⟨ws,_,run,?_,cap,run.seed_once lower rfl,fun pc => ?_⟩
  · unfold Flat.solve
    rw [if_pos nonempty]
    cases Vive.Analysis.Propagation.infer (Flat.rules step) code <;> rfl
  have each := run.count lower (by trivial) pc
  change (Propagation.visits ws).count pc ≤ (if pc < code.size then 2 else if pc = 0 then 1 else 0) at each
  split at each <;> (try split at each) <;> omega

end

private theorem arity (plan : CallFrame.Plan) (mayRefuse : Nat → Op → Bool) :
    Propagation.Arity (Flat.rules (VacantSuffix.outcomes plan mayRefuse)) 2 := by
  intro pc x ins
  change (VacantSuffix.outcomes plan mayRefuse pc x ins).length ≤ 2
  cases ins with
  | ret _ | fault | jump _ => simp [VacantSuffix.outcomes]
  | step op yes no =>
    unfold VacantSuffix.outcomes
    by_cases enabled : mayRefuse pc op <;> simp [enabled]
    cases VacantSuffix.effect x false op plan <;> simp

/-- The production pass skips propagation unless an instruction seeds
    a vacancy fact. When it runs, it issues PC zero once and every
    other instruction at most twice. This gives at most `2*n-1`
    issues and `4*n-2` successor demands for `n` instructions.
    The result is the actual certificate's table or a refusal. -/
theorem analyze (code : Array Instr) (plan : CallFrame.Plan) (mayRefuse : Nat → Op → Bool) :
    if code.any VacantSuffix.seeds then
      Measured (VacantSuffix.outcomes plan mayRefuse) code
        ((VacantSuffix.analyze code plan mayRefuse).map (·.states)) 2
    else VacantSuffix.analyze code plan mayRefuse = none := by
  split
  · rename_i seeded
    have nonempty : 0 < code.size := by
      by_cases ok : 0 < code.size
      · exact ok
      have same : code = #[] := Array.size_eq_zero_iff.mp (by omega)
      simp [same] at seeded
    have run := flat (arity plan mayRefuse) nonempty
    change Measured _ _ (VacantSuffix.solve code plan mayRefuse) _ at run
    simp [VacantSuffix.analyze,seeded]
    split <;> simp_all
  · rename_i none
    simp [VacantSuffix.analyze,none]

end ViveProofs.Cost.Vacancy
