-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.QueryProof
import Vive.Core.Requirements.Structural

namespace Vive.Core

open Analysis.Reachable
theorem ParamStep.collected (step : Ty → Option ParamStep) (t : Ty) :
    (collectFromRoots [t] step expand names).toOption.map List.eraseDups =
      (reachableFromRoots [t] (children step)).toOption.map
        fun nodes => (nodes.flatMap (parameters step)).eraseDups := by
  rw [collectFromRoots_toOption, Option.map_map]
  rfl

theorem Ty.collectParams_iff {step : Ty → Option ParamStep} {t : Ty} :
    (t.collectParams step).isSome ↔ ∃ xs, reachableFromRoots [t] (ParamStep.children step) = .ok xs := by
  unfold Ty.collectParams
  rw [ParamStep.collected]
  cases h : step t with
  | none =>
    constructor
    · intro no; contradiction
    rintro ⟨xs,got⟩
    obtain ⟨_,bound,closed⟩ := reachableFromRoots_exact got
    obtain ⟨_,allowed,_⟩ := closed _ ((bound _).mpr (.root List.mem_cons_self))
    simp [ParamStep.children,h] at allowed
  | some move =>
    cases move with
    | done =>
      constructor
      · intro _
        apply admits_iff_finite_solution.mpr
        refine ⟨[t],fun _ h => h,?_⟩
        intro x mem
        cases List.mem_singleton.mp mem
        exact ⟨[],by simp [ParamStep.children,h],by simp⟩
      · intro _; rfl
    | fields _ | element _ =>
      cases reachableFromRoots [t] (ParamStep.children step) <;> simp [Except.toOption]

theorem Ty.collectParams_step {step : Ty → Option ParamStep} {t : Ty} (ok : (t.collectParams step).isSome) :
    ∃ cs, ParamStep.children step t = .ok cs ∧ ∀ u ∈ cs, (u.collectParams step).isSome := by
  obtain ⟨xs,got⟩ := Ty.collectParams_iff.mp ok
  obtain ⟨_,covered,closed⟩ := reachableFromRoots_exact got
  obtain ⟨cs,defined,all⟩ := closed _ ((covered _).mpr (.root List.mem_cons_self))
  refine ⟨cs,defined,fun u h => Ty.collectParams_iff.mpr ?_⟩
  exact admits_iff_finite_solution.mpr ⟨xs,by simp [all u h],closed⟩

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
