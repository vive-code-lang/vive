-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Dependents.Closure
import Vive.Core.CallEffects.Sources
import Vive.Core.CallEffects.Storage.Terms

/-! Every nominal identified by the storage analysis has a field path
    to an actual provider or a field with an opaque host type. -/
namespace Vive.Core.CallPolicy.Storage

def Provider (r : Record) : Prop :=
  r.isHostOwned ∨ r.isHostView ∨ r.allocator.isSome ∨ r.disposer.isSome ∨ r.vtable ≠ [] ∨ ∃ f ∈ r.fields, Host f.ty

inductive Supplied (records : List Record) : String → Prop where
  | direct (record : r ∈ records) (origin : Provider r) : Supplied records r.name
  | field (record : r ∈ records) (member : f ∈ r.fields) (refers : Names f.ty n)
      (dependency : Supplied records n) : Supplied records r.name

def External (records : List Record) (t : Ty) : Prop :=
  Host t ∨ ∃ name, Names t name ∧ Supplied records name

private theorem provided_iff : provided r ↔ Provider r := by
  simp [provided,Provider,uses_iff,or_assoc]

private theorem seeds_iff : name ∈ seeds records ↔ ∃ r ∈ records, Provider r ∧ r.name = name := by
  simp [seeds,List.mem_filterMap,provided_iff]

private theorem edges_iff :
    (a,b) ∈ edges records ↔ ∃ r ∈ records, ∃ f ∈ r.fields, a = r.name ∧ Names f.ty b := by
  have fields (acc : List (String × String)) (r : Record) :
      (a,b) ∈ r.fields.foldl (fun es f => collect r.name es f.ty) acc ↔
        (a,b) ∈ acc ∨ ∃ f ∈ r.fields, a = r.name ∧ Names f.ty b :=
    mem_foldl _ _ (fun es f => collect_iff r.name f.ty es)
  unfold edges
  rw [mem_foldl records [] fields]
  simp

private theorem reachable (ran : dependents (edges records) (seeds records) = .ok names) :
    n ∈ names ↔ Supplied records n := by
  constructor
  · apply dependents_generated ran (Supplied records)
    · intro a source
      obtain ⟨r,member,origin,rfl⟩ := seeds_iff.mp source
      exact .direct member origin
    · intro a b edge dep
      obtain ⟨r,member,f,field,rfl,ref⟩ := edges_iff.mp edge
      exact .field member field ref dep
  · intro source
    induction source with
    | direct member origin =>
      exact (dependents_closed ran).1 (seeds_iff.mpr ⟨_,member,origin,rfl⟩)
    | field member field ref _ ih =>
      exact (dependents_closed ran).2 _ _ (edges_iff.mpr ⟨_,member,_,field,rfl,ref⟩) ih

/-- The nominal storage set is the least one containing the explicit
    providers and closed under field dependencies. -/
theorem resolve_iff {index : Std.HashSet String} (ran : resolve records = index) :
    index.contains name ↔ Supplied records name := by
  have eq : index = Dependents.members (edges records) (seeds records) := by
    rw [←ran,resolve]
    split <;> simp_all [Dependents.members]
  obtain ⟨_,walk⟩ := dependents_total (edges records) (seeds records)
  rw [eq,←Std.HashSet.mem_iff_contains,Dependents.members_iff walk,reachable walk]

theorem external_iff {index : Std.HashSet String} (ran : resolve records = index) :
    uses index.contains t ↔ External records t := by
  simp only [External,uses_iff,resolve_iff ran]

theorem native_iff {index : Index} (requested : policy != .noFault) (ran : CallPolicy.native policy p = index) :
    nativeInput index t ↔ External p.records t := by
  have active : (policy == .noFault) = false := by simpa [bne] using requested
  have infer : resolve p.records = index.providers := by
    rw [←ran,CallPolicy.native,if_neg (by simp [active])]
    rfl
  exact external_iff infer

end Vive.Core.CallPolicy.Storage
