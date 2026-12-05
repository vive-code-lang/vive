-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects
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

private theorem folded {step : List β → α → List β} {P : α → Prop} (xs : List α) (acc : List β)
    (site : ∀ acc a, x ∈ step acc a ↔ x ∈ acc ∨ P a) :
    x ∈ xs.foldl step acc ↔ x ∈ acc ∨ ∃ a ∈ xs, P a := by
  induction xs generalizing acc <;> simp_all [or_assoc]

private theorem edges_iff :
    (a,b) ∈ edges records ↔ ∃ r ∈ records, ∃ f ∈ r.fields, a = r.name ∧ Names f.ty b := by
  have fields (acc : List (String × String)) (r : Record) :
      (a,b) ∈ r.fields.foldl (fun es f => collect r.name es f.ty) acc ↔
        (a,b) ∈ acc ∨ ∃ f ∈ r.fields, a = r.name ∧ Names f.ty b :=
    folded _ _ (fun es f => collect_iff r.name f.ty es)
  unfold edges
  rw [folded records [] fields]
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
      apply Classical.byContradiction
      exact fun h => (unaffected_calls ran h).1 (seeds_iff.mpr ⟨_,member,origin,rfl⟩)
    | field member field ref _ ih =>
      apply Classical.byContradiction
      intro h
      exact (unaffected_calls ran h).2 _ (edges_iff.mpr ⟨_,member,_,field,rfl,ref⟩) ih

/-- The nominal storage set is the least one containing the explicit
    providers and closed under field dependencies. -/
theorem resolve_iff (ran : resolve records = .ok index) : index.contains name ↔ Supplied records name := by
  unfold resolve at ran
  dsimp only at ran
  split at ran
  · rename_i empty
    have done : dependents (edges records) (seeds records) = .ok [] := by simp [dependents,empty]
    cases Except.ok.inj ran
    simp [← reachable done]
  · simp only [pure_bind] at ran
    obtain ⟨_,walk,end_⟩ := Result.bind_ok ran
    cases Except.ok.inj end_
    rw [Std.HashSet.contains_ofList,List.contains_iff_mem,reachable walk]

theorem external_iff (ran : resolve records = .ok index) :
    nativeInput index t ↔ External records t := by
  simp only [External,nativeInput,uses_iff,resolve_iff ran]

theorem native_iff (requested : policy != .noFault) (ran : CallPolicy.native policy p = .ok index) :
    nativeInput index t ↔ External p.records t := by
  have active : (policy == .noFault) = false := by simpa [bne] using requested
  have infer : resolve p.records = .ok index := by simpa [CallPolicy.native,active] using ran
  exact external_iff infer

end Vive.Core.CallPolicy.Storage
