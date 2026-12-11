-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Assignments
import Vive.Core.Typing.Nominals.Terms

/-! Subterms of a supplied template and projections of its instances.
    Family dispatch can read arguments inside a substituted receiver. -/
namespace Vive.Core.TypeGrowth

open Typing.Nominals (terms parts self nested mem_terms smaller)
open TypeBindings (Env)

theorem component (child : u ∈ parts t) : u ∈ terms t := mem_terms.mpr (.inr ⟨_,child,self _⟩)

theorem component_depth (child : u ∈ parts t) : depth u < depth t := by
  cases t <;> simp [parts] at child
  case named n ts =>
    have := depths_le.mp (Nat.le_refl (depths ts)) _ child
    simp only [depth]; omega
  all_goals simp [child,depth]

theorem sub_depth (m : u ∈ terms t) : depth u ≤ depth t := by
  rcases mem_terms.mp m with rfl | ⟨c,h,hit⟩
  · exact Nat.le_refl _
  exact Nat.le_trans (sub_depth hit) (Nat.le_of_lt (component_depth h))
termination_by sizeOf t
decreasing_by exact smaller h

private def ownVar (outer : Bool) : Ty → List (String × Bool)
  | .var n => [(n,outer)]
  | _ => []

private theorem occurrences (t : Ty) (outer) :
    variables t outer = ownVar outer t ++ (parts t).flatMap (fun s => variables s true) := by
  cases t <;> simp [variables,ownVar,parts]

private theorem used (m : .var x ∈ terms t) (outer) : ∃ b, (x,b) ∈ variables t outer := by
  rw [occurrences]
  rcases mem_terms.mp m with rfl | ⟨c,h,hit⟩
  · exact ⟨_,List.mem_append_left _ List.mem_cons_self⟩
  obtain ⟨b,hb⟩ := used hit true
  exact ⟨b,List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,h,hb⟩)⟩
termination_by sizeOf t
decreasing_by exact Typing.Nominals.smaller h

theorem term_marked (m : .var x ∈ terms t) : (x,t != .var x) ∈ variables t := by
  obtain ⟨b,hit⟩ := used m false
  by_cases v : ∃ n, t = Ty.var n
  · obtain ⟨n,rfl⟩ := v
    simp_all [variables]
  have other : t ≠ .var x := fun bad => v ⟨_,bad⟩
  rw [bne_iff_ne.mpr other]; simpa [under v hit] using hit

theorem occurrence (seen : (n,g) ∈ variables t w) : Ty.var n ∈ terms t := by
  rw [occurrences] at seen
  rcases List.mem_append.mp seen with leaf | leaf
  · cases t <;> simp [ownVar] at leaf
    obtain ⟨rfl,_⟩ := leaf
    exact self _
  obtain ⟨child,h,s⟩ := List.mem_flatMap.mp leaf
  exact mem_terms.mpr (.inr ⟨_,h,occurrence s⟩)
termination_by sizeOf t
decreasing_by exact smaller h

theorem only_var (h : u ∈ terms (.var x)) : u = .var x := by
  rw [mem_terms] at h; simpa [parts] using h

/-- Each concrete argument is a subterm of its corresponding instantiated
    template. This covers both forwarding and unpacking a nominal receiver. -/
inductive Projection (env : Env) : List Ty → List Ty → Prop
| nil : Projection env [] []
| cons (part : value ∈ terms (t.subst env)) (tail : Projection env ts rest) : Projection env (t::ts) (value::rest)

namespace Projection

theorem apply_ (ts : List Ty) (env) : Projection env ts (ts.map (·.subst env)) := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih => exact .cons (self _) ih

theorem projected (parts_ : args ⊆ terms (t.subst env)) : Projection env (List.replicate args.length t) args := by
  induction args with
  | nil => exact .nil
  | cons x xs ih => exact .cons (parts_ List.mem_cons_self) (ih fun _ m => parts_ (List.mem_cons_of_mem _ m))

theorem size (h : Projection env ts args) : depths args ≤ depths (ts.map (·.subst env)) := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons m _ ih =>
    have one := sub_depth m
    simp only [depths,List.map_cons]
    omega

theorem position {ps : List String} (h : Projection env ts args) (hit : (ps.zip args).lookup n = some t) :
    ∃ x, (x,n) ∈ ts.zip ps ∧ t ∈ terms (x.subst env) := by
  induction h generalizing ps with
  | nil => simp at hit
  | cons m _ ih =>
    cases ps with
    | nil => simp at hit
    | cons key keys =>
      rw [List.zip_cons_cons,List.lookup_cons] at hit
      by_cases same : n = key
      · subst key
        simp at hit
        cases hit; exact ⟨_,List.mem_cons_self,m⟩
      rw [beq_eq_false_iff_ne.mpr same] at hit
      obtain ⟨x,slot,part⟩ := ih hit
      exact ⟨x,List.mem_cons_of_mem _ slot,part⟩

theorem lookup (project : Projection env ts args) (ps : List String) (n) :
    let v := (Ty.var n).subst (ps.zip args)
    match (ps.zip ts).lookup n with
    | none => v = .var n
    | some t => v ∈ terms (t.subst env) := by
  induction project generalizing ps with
  | nil => simp [Ty.subst]
  | cons part _ ih =>
    cases ps with
    | nil => simp [Ty.subst]
    | cons k ks =>
      cases same : n == k <;> simp only [Ty.subst,List.zip_cons_cons,List.lookup_cons,same]
      · simpa only [Ty.subst] using ih ks
      · exact part

end Projection
end Vive.Core.TypeGrowth
