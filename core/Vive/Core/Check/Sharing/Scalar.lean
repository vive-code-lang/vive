-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Names
import Vive.Core.Check.Sharing.ReadPlan
import Vive.Core.Check.Sharing.Roles

/-! Transfer each position in the inferred forwarding plan to the
    independent shared-argument contract. -/
namespace Vive.Core.ScalarInputs
open Typing

def ScalarStores (q : CheckedProc) := ∀ ins ∈ q.code.toList, ∀ j, stored ins = some j →
  ∀ s, q.decl.args[j]? = some s → s.ty.isScalar = false

structure ScalarScope (p : Checked) : Prop where
  methods : ∀ q ∈ p.procs, q.decl.nativeLeaf = none → q.decl.isMethod = false
  linked : ∀ q ∈ p.procs, ∀ w, q.decl.nativeLeaf ≠ some (.linked w)
  leaves : ∀ q ∈ p.procs, q.decl.nativeLeaf.isSome → q.code.isEmpty
  stores : ∀ q ∈ p.procs, ScalarStores q
  closed : ∀ q ∈ p.procs, q.decl.params = []

structure ScalarWorker (q : CheckedProc) : Prop where
  methods : q.decl.nativeLeaf = none → q.decl.isMethod = false
  linked : ∀ w, q.decl.nativeLeaf ≠ some (.linked w)
  leaves : q.decl.nativeLeaf.isSome → q.code.isEmpty
  stores : ScalarStores q
  closed : q.decl.params = []

theorem ScalarScope.worker (h : ScalarScope p) (m : q ∈ p.procs) : ScalarWorker q :=
  ⟨h.methods _ m,h.linked _ m,h.leaves _ m,h.stores _ m,h.closed _ m⟩

private theorem no_view {ty : Ty} (scalar : ty.isScalar) : ty.isView = false := by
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

private theorem eligible_slot (scope_ : ScalarWorker q)
    (input : eligible q i) : ∃ s, q.decl.args[i]? = some s ∧ s.ty.isScalar ∧ ProviderKeeps q.decl i s := by
  unfold eligible at input
  split at input
  · exact (external (scope_.linked) input).2
  rename_i native
  have leaf : q.decl.nativeLeaf = none := by cases eq : q.decl.nativeLeaf <;> simp_all
  cases hit : q.decl.args[i]? <;> simp only [hit,Option.any] at input <;> try contradiction
  simp only [scalarCandidate,scope_.methods leaf,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at input
  rename_i s
  have scalar : s.ty.isScalar := by
    cases e : s.ty <;> simp [scalarType,Ty.isScalar,scope_.closed,e] at input ⊢
  refine ⟨s,rfl,scalar,?_⟩
  simp only [ProviderKeeps,leaf]
  exact .inr ⟨input.1,.inl scalar⟩

private theorem forwarded (h : permits d xs i ins) : forwards i ins ⊆ xs := by
  unfold forwards
  split
  · intro child mem
    obtain ⟨⟨a,j⟩,at_,eq⟩ := List.mem_filterMap.mp mem
    by_cases same : a = i <;> simp [same] at eq
    subst child
    have done := List.all_eq_true.mp h (a,j) at_
    simp_all
  simp

/-- A certified position identifies a scalar and its provider contract.
    For a local implementation every site permits that scalar's use. -/
theorem Confirmed.input (ready : Confirmed xs r i) (scope_ : ScalarWorker q) (same : q.decl = r.decl) :
    ∃ s, q.decl.args[i]? = some s ∧ s.ty.isScalar ∧ ProviderKeeps q.decl i s ∧
      (q.decl.nativeLeaf = none → ∀ ins ∈ r.code.toList, permits q.decl xs i ins) := by
  cases ready with
  | linked leaf pos => exact (scope_.linked _ (same.symm ▸ leaf)).elim
  | external yes =>
    obtain ⟨live,s,hit,ty,keep⟩ := ScalarInputs.external scope_.linked (same.symm ▸ yes)
    exact ⟨s,hit,ty,keep,fun gone => by simp [gone] at live⟩
  | checked input rows =>
    have eq : eligible q i = eligible r i := by unfold eligible; rw [same]
    obtain ⟨s,hit,ty,keep⟩ := eligible_slot scope_ (eq.symm ▸ input)
    refine ⟨s,hit,ty,keep,fun _ ins present => ?_⟩
    obtain ⟨j,valid,at_⟩ := List.getElem_of_mem present
    have allowed := Array.all_eq_true.mp rows j (by simpa using valid)
    simp at at_
    rwa [at_,←same] at allowed

theorem permits_keeps (ty : t.isScalar)
    (separate : stored ins ≠ some i)
    (h : permits d xs i ins) : Keeps d i t ins ∧ forwards i ins ⊆ xs := by
  refine ⟨?_,forwarded h⟩
  unfold permits permitsWith at h
  split at h
  · exact call_keeps (no_view ty)
  · unfold formalKeeps at h
    split at h
    · simp [Keeps,no_view ty,h,show operands (.bank .cleanup) = ([],[]) from rfl]
    · exact scalar_keeps (no_view ty) separate h
  unfold Keeps
  split <;> simp_all

private theorem confirmed (scope_ : ScalarWorker q) (ready : Confirmed xs q i) :
    ∃ s, q.decl.args[i]? = some s ∧ ProviderKeeps q.decl i s ∧
      ∀ ins ∈ q.code.toList, Keeps q.decl i s.ty ins ∧ forwards i ins ⊆ xs := by
  obtain ⟨s,hit,ty,keep,rows⟩ := ready.input scope_ rfl
  refine ⟨s,hit,keep,fun ins present => ?_⟩
  have body : q.decl.nativeLeaf = none := by
    cases eq : q.decl.nativeLeaf
    · rfl
    simp [Array.isEmpty_iff.mp (scope_.leaves (by simp [eq]))] at present
  refine permits_keeps ty ?_ (rows body _ present)
  intro eq
  have impossible := scope_.stores ins present i eq s hit
  simp [ty] at impossible

theorem inSet (xs : List Formal) (k : Formal) : k ∈ Std.HashSet.ofList xs ↔ k ∈ xs := by
  simp [Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]

/-- A downstream concrete reader needs the checked position only at
    the declarations it keeps. The graph may still contain abstract
    procedures while read plans are being constructed. -/
def PositionKeeps (on : String → Nat → Bool) (xs : Shared) (key : Input) (q : CheckedProc) :=
  Found q.decl.args[key.2]? fun s => ProviderKeeps q.decl key.2 s ∧
    ∀ site ∈ q.code.toList.zipIdx, on key.1 site.2 →
      Keeps q.decl key.2 s.ty site.1 ∧ ∀ child ∈ forwards key.2 site.1, child ∈ xs

def RetainsAt (p : Checked) (on : String → Nat → Bool) (inside : CheckedProc → Prop) (xs : Shared) :=
  ∀ key ∈ xs.toList, Found (p.findProc? key.1) (fun q => inside q → PositionKeeps on xs key q)

theorem retains_at (ok : Retains p on xs) : RetainsAt p on inside xs := by
  intro key mem
  obtain ⟨q,found,info⟩ := ok key mem
  exact ⟨q,found,fun _ => info⟩

theorem ReadPlan.shares_at {inside : CheckedProc → Prop} (plan : ReadPlan p seed)
    (scope_ : ∀ q ∈ p.procs, inside q → ScalarWorker q) :
    ∃ held, seed ∈ held ∧ RetainsAt p on inside held := by
  obtain ⟨xs,entry,each⟩ := plan
  refine ⟨.ofList xs,(inSet _ _).mpr entry,?_⟩
  intro key mem
  obtain ⟨q,found,ok⟩ := each key ((inSet _ _).mp (by simpa using mem))
  refine ⟨q,found,?_⟩
  intro use
  obtain ⟨s,slot,keep,sites⟩ := confirmed (scope_ q (findDecl?_member found).1 use) ok
  refine ⟨s,slot,keep,?_⟩
  rintro ⟨ins,pc⟩ loc _
  obtain ⟨safe,children⟩ := sites _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp loc))
  exact ⟨safe,fun _ h => (inSet _ _).mpr (children h)⟩

theorem ReadPlan.shares (plan : ReadPlan p seed) (scope_ : ScalarScope p) :
    ∃ held, seed ∈ held ∧ Retains p on held := by
  obtain ⟨xs,key,info⟩ := plan.shares_at (on := on) (inside := fun _ => True) (fun _ m _ => scope_.worker m)
  refine ⟨xs,key,fun i hi => ?_⟩
  obtain ⟨q,found,ok⟩ := info i hi
  exact ⟨q,found,ok trivial⟩

end Vive.Core.ScalarInputs
