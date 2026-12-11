-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Closure

/-! Open method effects distinguish fixed exclusions from choices
    that may change when supplied with concrete type arguments. -/
namespace Vive.Core

private theorem contains_seed {α : Type} [BEq α] [Hashable α] [LawfulBEq α] {x : α}
    {edges : List (α × α)} {seeds found : List α} (run : dependents edges seeds = .ok found) (seed : x ∈ seeds) : x ∈ found :=
  Classical.byContradiction (fun h => (unaffected_calls run h).1 seed)

private theorem subgraph {α : Type} [BEq α] [Hashable α] [LawfulBEq α] {edges es : List (α × α)} {roots seeds found xs : List α}
    (full : dependents edges seeds = .ok found) (limited : dependents es roots = .ok xs)
    (sources : roots ⊆ seeds) (steps : es ⊆ edges) : xs ⊆ found := by
  intro x mem
  refine dependents_generated limited (· ∈ found) (fun _ m => contains_seed full (sources m)) ?_ x mem
  exact fun a b edge bad => Classical.byContradiction (fun h => (unaffected_calls full h).2 b (steps edge) bad)

structure OpenCallEffects.Routes (f : OpenCallEffects) (m : MethodTable) (blocked : Std.HashSet String) : Prop where
  table : f.methods = .ofList (m.filter fun (n,_) => f.dependent.contains n)
  retained : ∀ n k, CallPolicy.Methods.Dispatch m n k → n ∈ blocked → n ∈ f.dependent
  fixed : ∀ n, n ∈ f.intrinsic → n ∈ blocked

def CallRestrictions.Routes (r : CallRestrictions) (m : MethodTable) : Prop :=
  match r.openEffects with
  | none => ∀ n k, ¬ CallPolicy.Methods.Dispatch m n k
  | some f => f.Routes m r.blocked

/-- A name with possible redirects and an excluded implementation
    enters the dependent table. An intrinsic exclusion also belongs
    to the conservative name graph. -/
theorem Checked.restrictions_routes {p : Checked} (issued : p.callRestrictions insts policy = .ok r) :
    r.Routes p.methods := by
  obtain ⟨names,_,seeds,edges,_,walk,_,_,profile⟩ := Checked.restrictions_graph issued
  unfold CallRestrictions.Routes
  unfold CallPolicy.openEffects at profile
  dsimp only at profile
  split at profile
  · rename_i empty
    rw [← Except.ok.inj profile]
    simp [CallPolicy.Methods.Dispatch,List.isEmpty_iff.mp empty]
  split at profile
  · rename_i empty
    rw [← Except.ok.inj profile]
    intro n k reg
    have hit := reg.choice
    rw [List.isEmpty_iff.mp empty] at hit
    cases hit
  simp only [pure_bind] at profile
  obtain ⟨xs,intrinsic,profile⟩ := Result.bind_ok profile
  obtain ⟨ys,dependent,profile⟩ := Result.bind_ok profile
  rw [← Except.ok.inj profile]
  refine ⟨rfl,?_,?_⟩
  · intro n k dispatch denied
    have set := Std.HashSet.mem_iff_contains.mp denied
    have hit : n ∈ ys := contains_seed dependent (List.mem_filter.mpr ⟨dispatch.choice,by simp [set]⟩)
    simpa [Std.HashSet.mem_iff_contains] using hit
  · intro n mem
    rw [names]
    have less : xs ⊆ r.names := subgraph walk intrinsic (fun _ m => List.mem_append_right _ (List.mem_filter.mp m).1)
      (fun _ m => (List.mem_filter.mp m).1)
    have hit : n ∈ xs := by simpa [Std.HashSet.mem_iff_contains] using mem
    simpa [Std.HashSet.mem_iff_contains] using less hit

end Vive.Core
