-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Foreign

/-! Host grants required by the native exporter. The obligations follow
    the declaration origin or the transitive grants of a linked worker. -/
namespace ViveProofs.Exports
open Vive.Core

def LeafGrants (trusted : List String) (q : CheckedProc) : Prop :=
  match q.decl.nativeLeaf with
  | some (.linked w) => ∀ grant ∈ w.grants, grant ∈ trusted
  | some (.assembly _) => ("asm:" ++ q.decl.origin) ∈ trusted
  | some (.ambient _) => q.decl.origin ∈ trusted
  | _ => True

/-- An allocator is authorized by its record's defining module, including
    allocations needed by nested fields of the concrete slot types. -/
def AllocatorGrants (trusted : List String) (p : Checked) : Prop :=
  ∀ select, StorageAllocator.required? p.records = some select →
    ∃ allocators, select (p.procs.flatMap fun q => q.decl.slots.map (·.ty)) = .ok allocators ∧
      ∀ pair ∈ allocators, pair.1.origin ∈ trusted

structure Authorized (p : Checked) (trusted : List String) : Prop where
  foreign : ∀ q ∈ p.procs, ∀ symbol, q.decl.foreignSymbol = some symbol → q.decl.origin ∈ trusted
  allocators : AllocatorGrants trusted p
  leaves : ∀ q ∈ p.procs, LeafGrants trusted q

private theorem each (f : α → Unit → Result (ForInStep Unit)) (xs : List α) (P : α → Prop)
    (step : ∀ x z, f x () = .ok z ↔ P x ∧ z = .yield ()) :
    forIn xs () f = .ok () ↔ ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp [pure, Except.pure]
  | cons x xs ih =>
    rw [List.forIn_cons]
    cases e : f x () with
    | error msg =>
      have no : ¬ P x := by
        intro ok
        have h := (step x (.yield ())).mpr ⟨ok, rfl⟩
        rw [e] at h
        cases h
      simp [no, bind, Except.bind]
    | ok z =>
      obtain ⟨yes, rfl⟩ := (step x z).mp e
      simpa [yes, bind, Except.bind] using ih

private theorem andThen (u v : Result Unit) :
    (u >>= fun _ => v) = .ok () ↔ u = .ok () ∧ v = .ok () := by
  cases u <;> simp [bind, Except.bind]

private theorem bindOk (u : Result α) (v : α → Result Unit) :
    (u >>= v) = .ok () ↔ ∃ x, u = .ok x ∧ v x = .ok () := by
  cases u <;> simp [bind, Except.bind]

private theorem grants (trusted needs : List String) :
    needs.find? (fun x => !decide (x ∈ trusted)) = none ↔ ∀ grant ∈ needs, grant ∈ trusted := by simp

theorem nativeOrigins_iff (trusted : List String) (p : Checked) :
    checkNativeOrigins p trusted = .ok () ↔
      AllocatorGrants trusted p ∧ ∀ q ∈ p.procs, LeafGrants trusted q := by
  unfold checkNativeOrigins
  cases h : StorageAllocator.required? p.records <;>
    simp only [AllocatorGrants, h, reduceCtorEq, false_implies, implies_true, true_and,
      Option.some.injEq, forall_eq', pure_bind]
  case' some select =>
    rw [bindOk, ← exists_and_right]
    apply exists_congr
    intro pairs
    rw [andThen, and_assoc]
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · apply each
      intro pair z
      by_cases h : pair.1.origin ∈ trusted <;> simp [h, pure, Except.pure, bind, Except.bind, eq_comm]
  all_goals
    rw [andThen]
    simp only [pure, Except.pure, and_true]
    apply each
    intro q z
    simp only [LeafGrants]
    cases q.decl.nativeLeaf with
    | none => simp [pure, Except.pure, bind, Except.bind, eq_comm]
    | some leaf =>
      cases leaf <;> simp [pure, Except.pure, bind, Except.bind, eq_comm]

      case linked worker =>
        rw [← grants]
        cases worker.grants.find? (fun x => !decide (x ∈ trusted)) <;> simp
      all_goals split <;> simp_all

theorem authorized_iff (p : Checked) (trusted : List String) :
    Authorized p trusted ↔ checkForeignOrigins p trusted = .ok () ∧ checkNativeOrigins p trusted = .ok () := by
  rw [checkForeignOrigins_iff, nativeOrigins_iff]
  exact ⟨fun h => ⟨h.foreign, h.allocators, h.leaves⟩,fun ⟨f,a,l⟩ => ⟨f,a,l⟩⟩

end ViveProofs.Exports
