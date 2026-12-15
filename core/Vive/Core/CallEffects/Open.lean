-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Closure

/-! Open method effects distinguish fixed exclusions from choices
    that may change when supplied with concrete type arguments. -/
namespace Vive.Core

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
  dsimp only [Id.run] at profile
  split at profile
  · rename_i empty
    rw [←profile]
    simp [CallPolicy.Methods.Dispatch,List.isEmpty_iff.mp empty]
  split at profile
  · rename_i empty
    rw [←profile]
    intro n k reg
    have hit := reg.choice
    rw [List.isEmpty_iff.mp empty] at hit
    cases hit
  rw [←profile]
  refine ⟨rfl,?_,?_⟩
  · intro n k dispatch denied
    have set := Std.HashSet.mem_iff_contains.mp denied
    exact (Dependents.closed _ _).1 n (List.mem_filter.mpr ⟨dispatch.choice,by simp [set]⟩)
  · intro n mem
    obtain ⟨roots,follows⟩ := dependents_closed walk
    have included : n ∈ r.names := Dependents.generated (P := (· ∈ r.names)) mem
      (fun _ h => roots (List.mem_append_right _ (List.mem_filter.mp h).1))
      (fun a b e => follows a b (List.mem_filter.mp e).1)
    simpa [names,Std.HashSet.mem_iff_contains] using included

end Vive.Core
