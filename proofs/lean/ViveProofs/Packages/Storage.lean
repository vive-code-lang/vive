-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import ViveProofs.Exports.Origins

/-! Host storage authority follows concrete storage, including storage
    nested behind nominal fields. A phantom parameter contributes no edge. -/
namespace ViveProofs.Packages.Storage
open Vive.Core Vive.Analysis.Reachable

abbrev Providers := List (Record × StorageProvider)

/-- Resolve a nominal type's representation through the record index. -/
def children (rs : List Record) : Ty → Result (List Ty)
  | .named n args => return ((Record.byName rs)[n]?).toList.flatMap fun r => (r.fieldsAt args).map (·.ty)
  | .array _ e | .arrayPrefix _ e | .destinations e | .destination e | .cell e | .buf e | .slots e | .compact e | .ref e
  | .slice e | .view _ e => return [e]
  | _ => return []

theorem stored_eq : Ty.storedTypes (Record.byName rs) roots = reachableFromRoots roots (children rs) := by
  unfold Ty.storedTypes
  apply congrArg (reachableFromRoots roots)
  funext t
  cases t <;> rfl

def Stored (rs : List Record) (roots : List Ty) := Reach roots (children rs)

/-- Value disposal follows the nominal occurrence. Allocation follows its store. -/
def Owns (rs : List Record) (roots : List Ty) (r : Record) (a : StorageProvider) :=
  r ∈ rs ∧ a ∈ StorageProvider.ofRecord r ∧
    ∃ t, Stored rs roots t ∧ StorageProvider.site t = some (StorageProvider.key r.name a)

theorem stored_iff (run : Ty.storedTypes (Record.byName rs) roots = .ok ts) : t ∈ ts ↔ Stored rs roots t := by
  rw [stored_eq] at run
  exact (reachableFromRoots_exact run).2.1 t

open StorageProvider

private theorem present (m : a ∈ ofRecord r) : has r := by
  cases h : r.allocator <;> cases d : r.disposer <;> simp_all [ofRecord, has]

private def includes (ts : List Ty) (r : Record) :=
  (ofRecord r).filterMap fun a =>
    if (Std.HashSet.ofList (ts.filterMap site)).contains (key r.name a) then some (r,a) else none

private theorem includes_iff : (r,a) ∈ includes ts q ↔
    q = r ∧ a ∈ ofRecord q ∧ ∃ t ∈ ts, site t = some (key q.name a) := by
  simp [includes, and_comm, and_left_comm, and_assoc]

private theorem filter_hooks {rs : List Record} {keep : Record → Bool}
    (kept : ∀ r, ∀ x ∈ includes ts r, keep r) :
    (rs.filter keep).flatMap (includes ts) = rs.flatMap (includes ts) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : keep r
    · simp [h,ih]
    · have none : includes ts r = [] := List.eq_nil_iff_forall_not_mem.mpr fun x m => h (kept r x m)
      simp [h,ih,none]

private theorem select_eq : StorageProvider.select rs ts = rs.flatMap (includes ts) := by
  have kept : ∀ r, ∀ x ∈ includes ts r, has r := by
    rintro _ ⟨_,_⟩ hit
    exact present (includes_iff.mp hit).2.1
  rw [←filter_hooks kept]
  unfold StorageProvider.select StorageProvider.selector?
  dsimp only
  cases h : (rs.filter has).isEmpty
  · dsimp [guard,bind,Option.bind,pure]
    simp only [List.filterMap_flatMap,List.filterMap_map]
    rfl
  · rw [List.isEmpty_iff.mp h]
    rfl

theorem select_iff (rs : List Record) (ts : List Ty) :
    (r,a) ∈ StorageProvider.select rs ts ↔
      r ∈ rs ∧ a ∈ ofRecord r ∧ ∃ t ∈ ts, site t = some (key r.name a) := by
  simp [select_eq, includes_iff, and_left_comm]

theorem select_filter {allow : String → Bool}
    (covered : ∀ t ∈ ts, ∀ n k, site t = some (n, k) → allow n = true) :
    StorageProvider.select (rs.filter (allow ·.name)) ts = StorageProvider.select rs ts := by
  rw [select_eq, select_eq]
  apply filter_hooks
  rintro r ⟨_,_⟩ hit
  obtain ⟨_,_,t,m,found⟩ := includes_iff.mp hit
  exact covered t m _ _ found

def required (rs : List Record) (roots : List Ty) : Result Providers :=
  (StorageProvider.required? rs).elim (.ok []) (· roots)

private theorem definition (rs : List Record) (roots : List Ty) :
    required rs roots = if (rs.filter has).isEmpty then .ok []
      else do return StorageProvider.select rs (← Ty.storedTypes (Record.byName rs) roots) := by
  unfold required StorageProvider.required? StorageProvider.select StorageProvider.selector?
  dsimp only
  cases (rs.filter has).isEmpty <;> rfl

theorem required_iff (ran : required rs roots = .ok xs) : (r,a) ∈ xs ↔ Owns rs roots r a := by
  rw [definition] at ran
  split at ran
  · rename_i empty
    have none : ∀ q ∈ rs, has q = false := by simpa using empty
    cases ran
    constructor
    · intro m; cases m
    · rintro ⟨m,h,_⟩; exact (Bool.eq_false_iff.mp (none _ m) (present h)).elim
  · obtain ⟨ts,search,done⟩ := Result.bind_ok ran
    cases done
    rw [select_iff]
    have iff_ (t) : t ∈ ts ↔ Stored rs roots t := stored_iff search
    simp only [Owns,iff_]

theorem Stored.mono (sub : small ⊆ large) (m : Stored rs small t) : Stored rs large t := by
  unfold Stored at m ⊢
  induction m with
  | root h => exact .root (sub h)
  | step _ hit mem ih => exact .step ih hit mem

theorem Owns.mono (sub : small ⊆ large) (m : Owns rs small r a) : Owns rs large r a := by
  obtain ⟨member,chosen,t,path,name⟩ := m
  exact ⟨member,chosen,t,path.mono sub,name⟩

def slots (q : CheckedProc) := q.decl.slots.map (·.ty)

private theorem smaller (sub : small ⊆ large) (h : required rs large = .ok xs) :
    ∃ ys, required rs small = .ok ys := by
  rw [definition] at h ⊢
  cases e : (rs.filter has).isEmpty <;>
    simp only [e,Bool.false_eq_true,↓reduceIte] at h ⊢
  · obtain ⟨ts,hit,_⟩ := Result.bind_ok h
    rw [stored_eq] at hit
    obtain ⟨allowed,covered,close⟩ := admits_iff_finite_solution.mp ⟨ts,hit⟩
    obtain ⟨ys,used⟩ := admits_iff_finite_solution.mpr ⟨allowed,fun t m => covered t (sub m),close⟩
    rw [stored_eq,used]
    exact ⟨_,rfl⟩
  · exact ⟨[],rfl⟩

theorem subset (sub : small ⊆ large) (h : required rs large = .ok xs) :
    ∃ ys, required rs small = .ok ys ∧ ys ⊆ xs := by
  obtain ⟨ys,hit⟩ := smaller sub h
  refine ⟨ys,hit,?_⟩
  rintro ⟨r,a⟩ m
  exact (required_iff h).mpr (((required_iff hit).mp m).mono sub)

theorem authorized (h : Exports.StorageGrants grants p) (m : q ∈ p.procs) :
    ∃ xs, required p.records (slots q) = .ok xs ∧ ∀ v ∈ xs, v.2.callee? = none → v.1.origin ∈ grants := by
  have all : ∃ xs, required p.records (p.procs.flatMap slots) = .ok xs ∧ ∀ v ∈ xs, v.2.callee? = none → v.1.origin ∈ grants := by
    unfold required
    cases sel : StorageProvider.required? p.records with
    | none => exact ⟨[],rfl,by simp⟩
    | some f => exact h f sel
  obtain ⟨xs,got,trust⟩ := all
  have sub : slots q ⊆ p.procs.flatMap slots := fun {_} h => List.mem_flatMap.mpr ⟨q,m,h⟩
  obtain ⟨ys,hit,used⟩ := subset sub got
  exact ⟨ys,hit,fun v mem => trust v (used mem)⟩

/-- The host grants covering a program authorize every external provider needed
    through the slot types of any of its workers. -/
theorem trusted (allowed : Exports.StorageGrants grants p) (m : q ∈ p.procs)
    (needed : Owns p.records (slots q) r a) : a.callee? = none → r.origin ∈ grants := by
  obtain ⟨_,required,trust⟩ := authorized allowed m
  exact trust (r,a) ((required_iff required).mpr needed)

end ViveProofs.Packages.Storage
