-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth
import Vive.Core.Typing.Nominals.Terms

/-! Occurrences determine both which substitutions affect a type and
    which parameters grow when it is supplied as an argument. -/
namespace Vive.Core.TypeGrowth
open Typing.Nominals (terms parts self mem_terms smaller)

def parameters (t : Ty) := (variables t).map Prod.fst

/-- An occurrence carries the growth bit when its parameter lies under a constructor. -/
theorem variable_iff (t : Ty) (outer) :
    (name,g) ∈ variables t outer ↔ Ty.var name ∈ terms t ∧ g = (outer || t != .var name) := by
  induction t using Ty.rec (motive_2 := fun ts =>
    (name,g) ∈ ts.flatMap (fun x => variables x true) ↔ Ty.var name ∈ ts.flatMap terms ∧ g = true) generalizing outer
  case nil => simp
  case cons t ts one rest => simp only [List.flatMap_cons,List.mem_append,one,rest,Bool.true_or,or_and_right]
  all_goals rw [mem_terms]; simp [*,parts,variables,Lean.Grind.bne_eq_decide_not_eq]
  rintro rfl; simp

theorem occurrence (seen : (n,g) ∈ variables t w) : Ty.var n ∈ terms t :=
  ((variable_iff t w).mp seen).1

theorem term_marked (m : .var x ∈ terms t) : (x,t != .var x) ∈ variables t :=
  (variable_iff t false).mpr ⟨m,rfl⟩

theorem parameter_iff : name ∈ parameters t ↔ Ty.var name ∈ terms t := by
  constructor
  · intro hit
    obtain ⟨⟨_,_⟩,seen,rfl⟩ := List.mem_map.mp hit
    exact occurrence seen
  · exact fun hit => List.mem_map_of_mem (term_marked hit)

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

/-- Constraints contributed by an argument tuple, in argument order. -/
def arcs (caller callee : String) (params : List String) (types : List Ty) :=
  (types.zip params).flatMap fun (t,param) => (variables t).map (link caller callee param)

theorem add_eq (initial caller callee params ts) :
    add initial caller callee params ts = (arcs caller callee params ts).reverse ++ initial := by
  induction params generalizing initial ts with
  | nil => simp [add,arcs]
  | cons name ps ih =>
    cases ts with
    | nil => simp [add,arcs]
    | cons ty args =>
      rw [add,ih]
      simp [arcs]

theorem emits (pair : (t,param) ∈ ts.zip params) (v : (name,grow) ∈ variables t) :
    link caller callee param (name,grow) ∈ arcs caller callee params ts :=
  List.mem_flatMap.mpr ⟨_,pair,List.mem_map.mpr ⟨_,v,rfl⟩⟩

end Vive.Core.TypeGrowth
