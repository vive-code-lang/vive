-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.QueryProof
import Vive.Core.Requirements.Structural

namespace Vive.Core

open Analysis.Reachable in
theorem ParamStep.collected (step : Ty → Option ParamStep) (t : Ty) :
    (collectFromRoots [t] step expand names).toOption.map List.eraseDups =
      (reachableFromRoots [t] (children step)).toOption.map
        fun nodes => (nodes.flatMap (parameters step)).eraseDups := by
  rw [collectFromRoots_toOption, Option.map_map]
  rfl

private theorem keep_name {n : String} (xs seen : List String) (present : n ∈ xs ∨ n ∈ seen) :
    n ∈ List.eraseDups.loop xs seen := by
  induction xs generalizing seen with
  | nil => simpa [List.eraseDups.loop] using present
  | cons x xs ih =>
    simp only [List.eraseDups.loop]
    cases found : seen.elem x with
    | true =>
      have before : x ∈ seen := by simpa using found
      apply ih
      rcases present with first | prior
      · rcases List.mem_cons.mp first with rfl | tail
        · exact .inr before
        · exact .inl tail
      · exact .inr prior
    | false =>
      apply ih
      rcases present with first | prior
      · rcases List.mem_cons.mp first with rfl | tail
        · exact .inr List.mem_cons_self
        · exact .inl tail
      · exact .inr (List.mem_cons_of_mem _ prior)

/-- Every represented node permits the operation. Any residual requirements
    of that node occur in the root's summary, including along recursive paths. -/
theorem Ty.collectParams_covers {step : Ty → Option ParamStep} {t u : Ty}
    (admitted : t.collectParams step = some deps)
    (path : Analysis.Reachable.Reach [t] (ParamStep.children step) u) :
    (step u).isSome ∧ ∀ n ∈ ParamStep.parameters step u, n ∈ deps := by
  unfold Ty.collectParams at admitted
  rw [ParamStep.collected] at admitted
  cases root : step t with
  | none => simp [root] at admitted
  | some x =>
    cases x
    case done ns =>
      have same : u = t := by
        induction path with
        | root member => simpa using member
        | step _ called member ih =>
          rw [ih] at called
          simp [ParamStep.children,root] at called
          subst_vars
          contradiction
      subst u
      simp [root] at admitted
      simp [ParamStep.parameters,root,admitted]
    all_goals
      cases ran : Analysis.Reachable.reachableFromRoots [t] (ParamStep.children step) with
      | error => simp [root,ran,Except.toOption] at admitted
      | ok found =>
        obtain ⟨_, reach, defined⟩ := Analysis.Reachable.reachableFromRoots_exact ran
        have present := (reach u).2 path
        obtain ⟨_,good,_⟩ := defined u present
        refine ⟨?_, ?_⟩
        · cases h : step u <;> simp_all [ParamStep.children]
        · intro n hn
          simp [root,ran,Except.toOption] at admitted
          subst deps
          exact keep_name _ _ (.inl (List.mem_flatMap.mpr ⟨_,present,hn⟩))

end Vive.Core
