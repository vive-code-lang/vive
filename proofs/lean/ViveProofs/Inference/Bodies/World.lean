-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Context

/-! Ordinary calls can share open variables with their declarations.
    A ground assignment interprets all local names and procedure
    slots at once, so two calls to the same name use one contract. -/
namespace ViveProofs.Inference.Bodies
open Vive.Surface Vive.Surface.Elaboration Unification

abbrev Formal := Token × Var × ParamMode

structure Contract where
  inputs : List Ty
  result : Ty

structure World where
  locals : Names
  procedures : String → Option Contract
  introduced : String → Bool
  indices : String → Bool
  depth : Nat

def contract (σ : Assignment) (f : Signature) : Contract := ⟨f.params.toList.map (fun p => σ p.2.1),σ f.result⟩

def world (q : Problem) (σ : Assignment) : World :=
  { locals := named q σ
    procedures := fun n => q.signatures[n]?.map (contract σ)
    introduced := q.scope.contains
    indices := fun n => q.locals[n]?.any Local.countIndex
    depth := q.inside }

def scope (q : Problem) : Calls.Scope := ⟨q.env,q.binder?,q.templates,q.signatures⟩

def Allocated (q : Problem) := ∀ (n : String) f, q.signatures[n]? = some f →
  f.result < q.store.size ∧ ∀ slot ∈ f.params, slot.2.1 < q.store.size

/-- Unknown value parameters are permitted in a resource-free language.
    In a module declaring resources, the input must be determined
    to be a copyable value by the existing equations. -/
def Copyable (q : Problem) (i : Var) := (∀ t, q.env.isResource t = false) ∨
  ∃ t, (∀ σ, Model q.store σ → σ i = t) ∧ q.env.isResource t = false

def Callable (q : Problem) (name : Token) := ∃ f, Calls.Named (scope q) name (.procedure f) ∧
  ∀ slot ∈ f.params, Copyable q slot.2.1

structure Context (allowed : Token → Prop) (q : Problem) : Prop where
  ready : Ready q
  allocated : Allocated q
  calls : ∀ n, allowed n → Callable q n

theorem context (ok : Ready q) (bounds : Allocated q) : Context (Callable q) q := ⟨ok,bounds,fun _ h => h⟩

theorem same_scope (same : Same q z phase) : scope z = scope q := by
  have eq := congrArg scope same
  exact eq

theorem same_world (same : Same q z) : world z = world q := by
  funext σ
  unfold world
  rw [same.named,same.signatures,same.scope,same.locals,same.inside]

theorem Allocated.after (bounds : Allocated q) (state : Change q z cs phase) : Allocated z := by
  intro n f hit
  rw [state.same.signatures] at hit
  obtain ⟨r,ps⟩ := bounds n f hit
  exact ⟨Nat.lt_of_lt_of_le r state.size,fun x h => Nat.lt_of_lt_of_le (ps x h) state.size⟩

theorem Copyable.after (h : Copyable q i) (state : Change q z cs phase) : Copyable z i := by
  rcases h with free|⟨t,fixed,no⟩
  · exact .inl (state.same.env.symm ▸ free)
  · exact .inr ⟨t,fun σ m => fixed σ (state.preserves σ m),state.same.env.symm ▸ no⟩

theorem Context.after (ctx : Context allowed q) (state : Change q z cs phase) : Context allowed z := by
  refine ⟨state.ready,ctx.allocated.after state,?_⟩
  intro n use
  obtain ⟨f,decl,inputs⟩ := ctx.calls n use
  exact ⟨f,(same_scope state.same).symm ▸ decl,fun x h => (inputs x h).after state⟩

theorem Context.captures (ok : Context allowed q) : Captures q.store.size (world q) := by
  intro σ τ agree
  unfold world
  rw [ok.ready.captures σ τ agree]
  congr 1
  funext n
  cases h : q.signatures[n]? with
  | none => rfl
  | some f =>
    obtain ⟨r,params⟩ := ok.allocated n f h
    have args : f.params.toList.map (fun p => τ p.2.1) = f.params.toList.map (fun p => σ p.2.1) :=
      List.map_congr_left fun p h => agree _ (params p (Array.mem_toList.mp h))
    simp [contract,args,agree _ r]

def basis (allowed : Token → Prop) : Basis World :=
  ⟨Context allowed,world,Context.ready,Context.captures,Context.after,same_world⟩

theorem no_tag (h : Ordinary env t) : env.alternatives t = #[] := by
  obtain ⟨⟨name,rfl⟩,no⟩ := h
  simp [TypeEnv.isOutcome,Std.HashMap.contains_eq_isSome_getElem?] at no
  have miss : env.sums[name]? = none := by simpa using no
  simp [TypeEnv.alternatives,Std.HashMap.getD_eq_getD_getElem?,miss]

theorem selected (target : Calls.Named sc name (.procedure f)) (ok : ∀ t, hint = some t → Ordinary sc.env t) :
    (sc.select hint name).val = .procedure f := by
  apply (Calls.selected_iff ..).mpr
  refine .inr ⟨?_,target⟩
  intro t i got ⟨lt,_⟩
  simp [no_tag (ok _ got)] at lt

end ViveProofs.Inference.Bodies
