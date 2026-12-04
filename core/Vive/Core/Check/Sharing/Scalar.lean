-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Names
import Vive.Core.Check.Sharing.ReadPlan
import Vive.Core.Check.Sharing.Roles

/-! Transfer each position in the inferred forwarding plan to the
    independent shared-argument contract. -/
namespace Vive.Core.ScalarInputs
open Typing

def ScalarStores (q : CheckedProc) := ∀ j x v n y z, .step (.byteStore j x v n) y z ∈ q.code.toList →
  ∀ s, q.decl.args[j]? = some s → s.ty.isScalar = false

structure ScalarScope (p : Checked) : Prop where
  methods : ∀ q ∈ p.procs, q.decl.nativeLeaf = none → q.decl.isMethod = false
  linked : ∀ q ∈ p.procs, ∀ w, q.decl.nativeLeaf ≠ some (.linked w)
  leaves : ∀ q ∈ p.procs, q.decl.nativeLeaf.isSome → q.code.isEmpty
  stores : ∀ q ∈ p.procs, ScalarStores q

private theorem no_bytes {ty : Ty} (scalar : ty.isScalar) : ty.isByteView = false := by
  cases ty <;> first | rfl | contradiction

private theorem external (noLink : ∀ w, d.nativeLeaf ≠ some (.linked w))
    (issued : Foreign.retainedInput d i) :
    d.nativeLeaf.isSome ∧ ∃ s, d.args[i]? = some s ∧ s.ty.isScalar ∧ ProviderKeeps d i s := by
  simp only [Foreign.retainedInput,Bool.and_eq_true] at issued
  obtain ⟨⟨live,_⟩,slot⟩ := issued
  cases hit : d.args[i]? <;> simp only [hit,Option.any,Bool.and_eq_true] at slot <;> try contradiction
  rename_i s
  refine ⟨live,s,rfl,slot.1.1.2,?_⟩
  unfold ProviderKeeps
  split
  · rename_i w eq
    exact (noLink w eq).elim
  · exact .inr ⟨slot.1.1.1.2,slot.1.2,slot.2⟩
  · simp_all

private theorem eligible_slot (scope_ : ScalarScope p) (member : q ∈ p.procs)
    (input : eligible q i) : ∃ s, q.decl.args[i]? = some s ∧ s.ty.isScalar ∧ ProviderKeeps q.decl i s := by
  unfold eligible at input
  split at input
  · exact (external (scope_.linked _ member) input).2
  rename_i native
  have leaf : q.decl.nativeLeaf = none := by cases eq : q.decl.nativeLeaf <;> simp_all
  simp only [scope_.methods _ member leaf,Bool.false_eq_true,↓reduceIte] at input
  cases hit : q.decl.args[i]? <;> simp only [hit,Option.any,Bool.and_eq_true] at input <;> try contradiction
  refine ⟨_,rfl,input.2,?_⟩
  simp only [ProviderKeeps,leaf]
  exact .inr ⟨input.1,.inl input.2⟩

private theorem forwarded (h : permits xs i ins) : forwards i ins ⊆ xs := by
  unfold forwards
  split
  · intro child mem
    obtain ⟨⟨a,j⟩,at_,eq⟩ := List.mem_filterMap.mp mem
    by_cases same : a = i <;> simp [same] at eq
    subst child
    have done := List.all_eq_true.mp h (a,j) at_
    simp_all
  simp

private theorem permitted (store : ScalarStores q) (site : ins ∈ q.code.toList)
    (hit : q.decl.args[i]? = some s) (ty : s.ty.isScalar) (h : permits xs i ins) :
    Keeps q.decl i s.ty ins := by
  unfold permits at h
  split at h
  · exact call_keeps (no_bytes ty)
  · refine scalar_keeps (no_bytes ty) ?_ h
    rintro j x v n rfl rfl
    have impossible := store _ _ _ _ _ _ site s hit
    simp [ty] at impossible
  unfold Keeps
  split <;> simp_all

private theorem confirmed (scope_ : ScalarScope p) (member : q ∈ p.procs) (ready : Confirmed xs q i) :
    ∃ s, q.decl.args[i]? = some s ∧ ProviderKeeps q.decl i s ∧
      ∀ ins ∈ q.code.toList, Keeps q.decl i s.ty ins ∧ forwards i ins ⊆ xs := by
  cases ready with
  | linked leaf pos => exact (scope_.linked _ member _ leaf).elim
  | external yes =>
    obtain ⟨live,s,hit,_,kept⟩ := external (scope_.linked _ member) yes
    refine ⟨s,hit,kept,?_⟩
    simp [Array.isEmpty_iff.mp (scope_.leaves _ member live)]
  | checked input rows =>
    obtain ⟨s,hit,ty,kept⟩ := eligible_slot scope_ member input
    refine ⟨s,hit,kept,fun ins present => ?_⟩
    obtain ⟨index,valid,at_⟩ := List.getElem_of_mem present
    have allowed := Array.all_eq_true.mp rows index (by simpa using valid)
    simp at at_
    rw [at_] at allowed
    exact ⟨permitted (scope_.stores _ member) present hit ty allowed,forwarded allowed⟩

private theorem inSet (xs : List Formal) (k : Formal) : k ∈ Std.HashSet.ofList xs ↔ k ∈ xs := by
  simp [Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]

theorem ReadPlan.shares (plan : ReadPlan p seed) (scope_ : ScalarScope p) :
    ∃ held, seed ∈ held ∧ Retains p on held := by
  obtain ⟨xs,entry,each⟩ := plan
  refine ⟨.ofList xs,(inSet _ _).mpr entry,?_⟩
  intro key mem
  obtain ⟨q,found,ok⟩ := each key ((inSet _ _).mp (by simpa using mem))
  obtain ⟨s,slot,keep,sites⟩ := confirmed scope_ (findDecl?_member found).1 ok
  refine ⟨q,found,s,slot,keep,?_⟩
  rintro ⟨ins,pc⟩ loc _
  have at_ := List.mem_zipIdx_iff_getElem?.mp loc
  obtain ⟨safe,children⟩ := sites _ (List.mem_of_getElem? at_)
  exact ⟨safe,fun _ h => (inSet _ _).mpr (children h)⟩

end Vive.Core.ScalarInputs

