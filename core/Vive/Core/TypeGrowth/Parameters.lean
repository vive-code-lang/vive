-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Variables
import Vive.Core.Typing.Nominals.Terms

/-! Substitute only the variables occurring in a type. The rank and
    finite-assignment proofs build on this structural law. -/
namespace Vive.Core.TypeGrowth
open Typing.Nominals (terms parts self mem_terms smaller)

def parameters (t : Ty) := (variables t).map Prod.fst

private theorem variable_in_terms (t : Ty) (outer) :
    name ∈ (variables t outer).map Prod.fst ↔ Ty.var name ∈ terms t := by
  induction t using Ty.rec (motive_2 := fun ts =>
    name ∈ (ts.flatMap (fun x => variables x true)).map Prod.fst ↔
      Ty.var name ∈ ts.flatMap terms) generalizing outer
  case nil => simp
  case cons t ts one rest => simp only [List.flatMap_cons,List.map_append,List.mem_append,one,rest]
  all_goals rw [mem_terms]; simp [*,parts,variables]

theorem parameter_iff : name ∈ parameters t ↔ Ty.var name ∈ terms t := variable_in_terms t false

theorem occurrence (seen : (n,g) ∈ variables t w) : Ty.var n ∈ terms t :=
  (variable_in_terms t w).mp (List.mem_map_of_mem seen)

theorem subst_eq (h : ∀ n ∈ parameters p, (Ty.var n).subst a = (Ty.var n).subst b) : p.subst a = p.subst b := by
  have sub : ∀ c ∈ parts p, c.subst a = c.subst b := by
    intro c hc
    apply subst_eq
    intro n hn
    exact h n (parameter_iff.mpr (mem_terms.mpr (.inr ⟨c,hc,parameter_iff.mp hn⟩)))
  cases p
  case var name => exact h name (parameter_iff.mpr (self _))
  case named name args => simp only [Ty.subst]; congr 1; exact List.map_congr_left sub
  all_goals simp only [Ty.subst] <;> congr 1 <;> exact sub _ List.mem_cons_self
termination_by sizeOf p
decreasing_by exact smaller hc

/-- Enumerate a substitution for each choice of a type at each parameter.
    The same name may appear at several positions. -/
def contexts (domain : String → List Ty) : List String → List (List (String × Ty))
  | [] => [[]]
  | k :: ks => (domain k).flatMap fun t => (contexts domain ks).map ((k,t) :: ·)

/-- Every allowed substitution agrees with one of the enumerated contexts. -/
theorem realize (needed : ∀ n ∈ ps, (Ty.var n).subst env ∈ values n) :
    ∃ bs ∈ contexts values ps, ∀ n ∈ ps, (Ty.var n).subst bs = (Ty.var n).subst env := by
  induction ps with
  | nil => exact ⟨[],List.mem_cons_self,by simp⟩
  | cons p ps ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp needed
    obtain ⟨tail,m,all⟩ := ih rest
    refine ⟨_,List.mem_flatMap.mpr ⟨_,one,List.mem_map_of_mem m⟩,fun n h => ?_⟩
    by_cases same : n = p
    · simp [Ty.subst,same]
    simpa [Ty.subst,List.lookup_cons,beq_eq_false_iff_ne.mpr same] using all n ((List.mem_cons.mp h).resolve_left same)

end Vive.Core.TypeGrowth
