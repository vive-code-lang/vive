-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Except
import Vive.Core.Foreign.Origins

/-! Host grants required by the native exporter. The obligations follow
    the declaration origin or the transitive grants of a linked worker. -/
namespace ViveProofs.Exports
open Vive.Core

def LeafGrants (trusted : List String) (q : CheckedProc) : Prop :=
  match q.decl.nativeLeaf with
  | some (.linked w) => ∀ grant ∈ w.grants, grant ∈ trusted
  | some (.assembly _) => ("asm:" ++ q.decl.origin) ∈ trusted
  | some (.region ..) => ("region:" ++ q.decl.origin) ∈ trusted
  | some (.ambient _) => q.decl.origin ∈ trusted
  | _ => True

theorem hostOrigins_iff : name ∈ StorageProvider.hostOrigins storage ↔
    ∃ r a, (r,a) ∈ storage ∧ a.callee? = none ∧ r.origin = name := by
  simp [StorageProvider.hostOrigins,List.mem_filterMap,Prod.exists]

/-- External storage providers require the record's defining module, including
    pool and disposal hooks on nested field types. -/
def StorageGrants (trusted : List String) (p : Checked) : Prop :=
  ∀ select, StorageProvider.required? p.records = some select →
    ∃ storage, select (p.procs.flatMap fun q => q.decl.slots.map (·.ty)) = .ok storage ∧
      ∀ pair ∈ storage, pair.2.callee? = none → pair.1.origin ∈ trusted

structure Authorized (p : Checked) (trusted : List String) : Prop where
  foreign : ∀ q ∈ p.procs, ∀ symbol, q.decl.foreignSymbol = some symbol → q.decl.origin ∈ trusted
  storage : StorageGrants trusted p
  leaves : ∀ q ∈ p.procs, LeafGrants trusted q

private theorem leaf_iff (q : CheckedProc) (trusted : List String) :
    NativeOrigins.leaf? trusted.contains q = none ↔ LeafGrants trusted q := by
  cases k : q.decl.nativeLeaf with
  | none => simp [NativeOrigins.leaf?, LeafGrants, k]
  | some leaf => cases leaf <;> simp [NativeOrigins.leaf?, LeafGrants, CheckedProc.providerGrants, Proc.providerGrants, k]

private theorem hook_iff (s : Record × StorageProvider) (trusted : List String) :
    NativeOrigins.storage? trusted.contains s = none ↔
      (s.2.callee? = none → s.1.origin ∈ trusted) := by
  cases h : s.2.callee? <;> simp [NativeOrigins.storage?, h]

theorem storageProviders_iff (p : Checked) (trusted : List String) :
    StorageGrants trusted p ↔ ∃ storage, p.storageProviders = .ok storage ∧
      ∀ pair ∈ storage, pair.2.callee? = none → pair.1.origin ∈ trusted := by
  unfold StorageGrants Checked.storageProviders
  cases StorageProvider.required? p.records <;> simp [pure, Except.pure]

private theorem andThen (u v : Result Unit) :
    (u >>= fun _ => v) = .ok () ↔ u = .ok () ∧ v = .ok () := by
  cases u <;> simp [bind, Except.bind]

theorem authorized_iff (p : Checked) (trusted : List String) :
    Authorized p trusted ↔ checkNativeOrigins p trusted = .ok () := by
  change Authorized p trusted ↔ (checkForeignOrigins p trusted >>= fun _ =>
    p.storageProviders >>= fun storage =>
    NativeOrigins.check storage (NativeOrigins.storage? trusted.contains) >>= fun _ =>
    NativeOrigins.check p.procs (NativeOrigins.leaf? trusted.contains)) = .ok ()
  rw [andThen, checkForeignOrigins_iff, except_bind_ok_iff]
  simp only [andThen, NativeOrigins.check_iff, hook_iff, leaf_iff]
  constructor
  · rintro ⟨foreign, storage, leaves⟩
    obtain ⟨providers, read, held⟩ := (storageProviders_iff p trusted).mp storage
    exact ⟨foreign, providers, read, held, leaves⟩
  · rintro ⟨foreign, providers, read, held, leaves⟩
    exact ⟨foreign, (storageProviders_iff p trusted).mpr ⟨providers, read, held⟩, leaves⟩

end ViveProofs.Exports
