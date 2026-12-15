-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StorageInputs.Permissions
import ViveProofs.Packages.Storage.Substitution

/-! Interpret the type conditions on a shared loan. -/
namespace ViveProofs.Packages.Loans
open Vive.Core Storage

private theorem indexed (names : List String) (args : List Ty)
    (arity : args.length = names.length) (member : n ∈ names) :
    ∃ i, names.idxOf? n = some i ∧ args[i]? = some ((Ty.var n).subst (names.zip args)) := by
  induction names generalizing args with
  | nil => simp at member
  | cons s names ih =>
    cases args with
    | nil => simp at arity
    | cons t args =>
      by_cases head : s = n
      · subst s
        exact ⟨0,by simp [List.idxOf?_cons],by simp [Ty.subst,List.lookup]⟩
      obtain ⟨i,slot,atIndex⟩ := ih args (by simpa using arity) (by simpa [Ne.symm head] using member)
      refine ⟨i+1,by simp [List.idxOf?_cons,head,slot],?_⟩
      simpa [Ty.subst,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm head)] using atIndex

/-- A fixed destination rules out the loan. Each supplied argument listed by
    index must contain no destination arena in storage. -/
def Satisfies (rs : List Record) (args : List Ty) (deps : List (Option Nat)) :=
  ∀ k ∈ deps, k.elim False fun j => ∀ t, args[j]? = some t → ArenaFree rs t

private theorem scalarFree (scalar : t.isScalar) : ArenaFree rs t := by
  have empty : children rs t = .ok [] := by cases t <;> simp_all [Ty.isScalar,children,pure,Except.pure]
  have onlyRoot : ∀ u, Stored rs [t] u → u = t := by
    intro u seen
    induction seen with
    | root hit => exact List.mem_singleton.mp hit
    | step _ called member ih =>
      rw [ih,empty] at called
      simp [← Except.ok.inj called] at member
  intro e hit
  rw [← onlyRoot _ hit] at scalar
  contradiction

/-- Omitting conditions discharged by a scalar trigger preserves exactly
    the substitutions permitted by all applicable rows. -/
theorem duties (checks : ReadTrigger → Prop) (args : List Ty)
    (scalar : ∀ i, checks (.scalar i) → ∀ t, args[i]? = some t → t.isScalar) :
    (∀ r ∈ StorageInputs.duties rows, (∀ role ∈ r.ifChecked, checks role) →
      Satisfies rs args [r.withoutDestinations]) ↔
    (∀ scope k, (scope,k) ∈ rows → (∀ role ∈ scope, checks role) → Satisfies rs args [k]) := by
  constructor
  · intro h scope k mem active
    by_cases done : k.any (fun i => scope.contains (.scalar i))
    · cases k with
      | none => contradiction
      | some i =>
        have hit : ReadTrigger.scalar i ∈ scope := by simpa using done
        simp only [Satisfies,List.mem_singleton,forall_eq,Option.elim_some]
        exact fun t m => scalarFree (scalar i (active _ hit) t m)
    · have hit : ConditionalRead.mk scope k ∈ StorageInputs.duties rows :=
        List.mem_filterMap.mpr ⟨(scope,k),mem,by simp only [if_neg done]⟩
      exact h _ hit active
  · intro h r mem active
    obtain ⟨⟨scope,k⟩,hit,eq⟩ := List.mem_filterMap.mp mem
    dsimp only [Prod.casesOn] at eq
    split at eq <;> cases eq
    exact h scope k hit active

/-- A finite checked representation with its actual type arguments. -/
structure Substitution (rs : List Record) (d : Proc) (args : List Ty) (ty : Ty) : Prop where
  checked : ∃ stored, Ty.storedTypes (Record.byName rs) [ty] = .ok stored
  typed : TypedLayouts rs ty
  arity : args.length = d.params.length
  bound : ∀ n, Stored rs [ty] (.var n) → n ∈ d.params
  numeric : ∀ n, ScalarInputs.scalarType d (.var n) → ((Ty.var n).subst (d.params.zip args)).isScalar

/-- The conditions reported for a loan target describe exactly when its
    substituted representation is free of destination arenas. -/
theorem Substitution.exact (valid : Substitution rs d args root) :
    Satisfies rs args (StorageInputs.exposed (Record.byName rs) d root) ↔
      ArenaFree rs (root.subst (d.params.zip args)) := by
  obtain ⟨⟨stored,run⟩,typed,arity,bound,numeric⟩ := valid
  rw [free_subst typed]
  simp only [StorageInputs.exposed,run,Except.toOption,Option.getD_some]
  split
  · rename_i hit
    have blocked : ¬ArenaFree rs root := by
      intro free
      have clean := (noDestinations_iff run).mpr free
      exact Bool.noConfusion (clean.symm.trans hit)
    simp [Satisfies,blocked]
  · rename_i clean
    have none : stored.any (· matches .destinations _) = false := Bool.eq_false_iff.mpr clean
    constructor
    · intro all
      refine ⟨(noDestinations_iff run).mp none, ?_⟩
      intro n seen
      by_cases scalar : ScalarInputs.scalarType d (.var n)
      · exact scalarFree (numeric n scalar)
      obtain ⟨i,index,loc⟩ := indexed d.params args arity (bound n seen)
      exact all (some i) (List.mem_filterMap.mpr ⟨.var n,(stored_iff run).mpr seen,by simp [scalar,index]⟩) _ loc
    · rintro ⟨_,all⟩ k hit
      obtain ⟨ty,seen,row⟩ := List.mem_filterMap.mp hit
      cases ty with
      | var n =>
        have seen := (stored_iff run).mp seen
        obtain ⟨i,index,loc⟩ := indexed d.params args arity (bound n seen)
        have eq : k = some i := by simp_all
        subst k
        intro t hit
        rw [loc] at hit
        rw [← Option.some.inj hit]
        exact all n seen
      | _ => simp at row

end ViveProofs.Packages.Loans
