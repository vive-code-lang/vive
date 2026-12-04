-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Origins

/-! Host allocator authority follows concrete storage, including storage
    nested behind nominal fields. A phantom parameter contributes no edge. -/
namespace ViveProofs.Packages.Storage
open Vive.Core Vive.Analysis.Reachable

abbrev Allocators := List (Record × StorageAllocator)

/-- Resolve a nominal type's representation through the record index. -/
def fields (rs : List Record) := Std.HashMap.ofList (rs.map fun r => (r.name,r))

def children (rs : List Record) : Ty → Result (List Ty)
  | .named n args => return ((fields rs)[n]?).toList.flatMap fun r => (r.fieldsAt args).map (·.ty)
  | .array _ e | .destinations e | .destination e | .cell e | .buf e | .slots e | .compact e | .ref e
  | .slice e | .view _ e => return [e]
  | _ => return []

def Stored (rs : List Record) (roots : List Ty) := Reach roots (children rs)

/-- Only a backing allocation for the resident type uses its pool. -/
def resident : Ty → Option String
  | .destinations (.named n _) | .cell (.named n _) | .buf (.named n _) | .slots (.named n _)
  | .compact (.named n _) => some n
  | _ => none

def Owns (rs : List Record) (roots : List Ty) (r : Record) (a : StorageAllocator) :=
  r ∈ rs ∧ r.allocator = some a ∧ ∃ t, Stored rs roots t ∧ resident t = some r.name

theorem stored_iff (run : Ty.storedTypes (fields rs) roots = .ok ts) : t ∈ ts ↔ Stored rs roots t := by
  have h : reachableFromRoots roots (children rs) = .ok ts := run
  exact (reachableFromRoots_exact h).2.1 t

private def includes (ts : List Ty) (r : Record) : Option (Record × StorageAllocator) := do
  let a ← r.allocator
  guard ((Std.HashSet.ofList (ts.filterMap resident)).contains r.name)
  return (r,a)

private theorem includes_iff : includes ts q = some (r,a) ↔
    q = r ∧ q.allocator = some a ∧ ∃ t ∈ ts, resident t = some q.name := by
  unfold includes
  have eq : (Std.HashSet.ofList (ts.filterMap resident)).contains q.name ↔ ∃ t ∈ ts, resident t = some q.name := by simp
  rw [←eq]
  cases q.allocator <;> cases (Std.HashSet.ofList (ts.filterMap resident)).contains q.name <;>
    simp [guard,bind,Option.bind,pure,failure]

theorem select_iff (rs : List Record) (ts : List Ty) :
    (r,a) ∈ StorageAllocator.select rs ts ↔
      r ∈ rs ∧ r.allocator = some a ∧ ∃ t ∈ ts, resident t = some r.name := by
  unfold StorageAllocator.select
  cases h : rs.any (·.allocator.isSome) <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  · have : ∀ q ∈ rs, q.allocator = none := by simpa using h
    constructor
    · intro m; cases m
    · rintro ⟨m,h,_⟩; rw [this _ m] at h; cases h
  · change (r,a) ∈ rs.filterMap (includes ts) ↔ _
    simp only [List.mem_filterMap,includes_iff]
    exact ⟨fun ⟨x,m,eq,h⟩ => eq ▸ ⟨m,h⟩,fun ⟨m,h⟩ => ⟨r,m,rfl,h⟩⟩

private theorem select_eq : StorageAllocator.select rs ts = rs.filterMap (includes ts) := by
  unfold StorageAllocator.select
  cases h : rs.any (·.allocator.isSome)
  · have empty : ∀ r ∈ rs, r.allocator = none := by simpa using h
    have no := List.filterMap_eq_nil_iff.mpr (show ∀ r ∈ rs, includes ts r = none from
      fun r hr => by simp [includes,empty r hr])
    simp only [Bool.not_false,↓reduceIte]
    exact no.symm
  · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
    rfl

theorem select_filter {allow : String → Bool} (covered : ∀ t ∈ ts, ∀ n, resident t = some n → allow n = true) :
    StorageAllocator.select (rs.filter (allow ·.name)) ts = StorageAllocator.select rs ts := by
  rw [select_eq,select_eq,List.filterMap_filter]
  congr 1
  funext r
  cases read : includes ts r
  · simp
  · rename_i row
    obtain ⟨k,a⟩ := row
    obtain ⟨_,_,_,ht,used⟩ := includes_iff.mp read
    simp [covered _ ht _ used]

def required (rs : List Record) (roots : List Ty) : Result Allocators :=
  (StorageAllocator.required? rs).elim (.ok []) (· roots)

theorem required_iff (ran : required rs roots = .ok xs) : (r,a) ∈ xs ↔ Owns rs roots r a := by
  unfold required StorageAllocator.required? at ran
  let providers := rs.filter (·.allocator.isSome)
  cases empty : providers.isEmpty <;>
    simp only [providers] at empty <;> simp [empty,guard,bind,Option.bind,pure] at ran
  · obtain ⟨ts,search,done⟩ := Result.bind_ok ran
    cases done
    rw [select_iff]
    have iff_ (t) : t ∈ ts ↔ Stored rs roots t := stored_iff search
    unfold Owns
    simp only [List.mem_filter,iff_]
    constructor
    · exact fun ⟨⟨member,_⟩,rest⟩ => ⟨member,rest⟩
    · exact fun ⟨member,eq,rest⟩ => ⟨⟨member,by simp [eq]⟩,eq,rest⟩
  · have : ∀ q ∈ rs, q.allocator = none := by simpa using empty
    subst xs
    constructor
    · intro m; cases m
    · rintro ⟨m,h,_⟩; rw [this _ m] at h; cases h

theorem Stored.mono (sub : small ⊆ large) (m : Stored rs small t) : Stored rs large t := by
  unfold Stored at m ⊢
  induction m with
  | root h => exact .root (sub h)
  | step _ hit mem ih => exact .step ih hit mem

theorem Owns.mono (sub : small ⊆ large) (m : Owns rs small r a) : Owns rs large r a := by
  obtain ⟨member,chosen,t,path,name⟩ := m
  exact ⟨member,chosen,t,path.mono sub,name⟩

def slots (q : CheckedProc) := q.decl.slots.map (·.ty)

private theorem definition (rs : List Record) (roots : List Ty) :
    let providers := rs.filter (·.allocator.isSome)
    required rs roots = if providers.isEmpty then .ok []
      else do return StorageAllocator.select providers (← Ty.storedTypes (fields rs) roots) := by
  unfold required StorageAllocator.required?
  dsimp only
  cases (rs.filter (·.allocator.isSome)).isEmpty <;> rfl

private theorem smaller (sub : small ⊆ large) (h : required rs large = .ok xs) :
    ∃ ys, required rs small = .ok ys := by
  rw [definition] at h ⊢
  cases e : (rs.filter (·.allocator.isSome)).isEmpty <;>
    simp only [e,Bool.false_eq_true,↓reduceIte] at h ⊢
  · obtain ⟨ts,hit,_⟩ := Result.bind_ok h
    change reachableFromRoots large (children rs) = .ok ts at hit
    obtain ⟨allowed,covered,close⟩ := admits_iff_finite_solution.mp ⟨ts,hit⟩
    obtain ⟨ys,used⟩ := admits_iff_finite_solution.mpr ⟨allowed,fun t m => covered t (sub m),close⟩
    change Ty.storedTypes (fields rs) small = .ok ys at used
    rw [used]
    exact ⟨_,rfl⟩
  · exact ⟨[],rfl⟩

theorem subset (sub : small ⊆ large) (h : required rs large = .ok xs) :
    ∃ ys, required rs small = .ok ys ∧ ys ⊆ xs := by
  obtain ⟨ys,hit⟩ := smaller sub h
  refine ⟨ys,hit,?_⟩
  rintro ⟨r,a⟩ m
  exact (required_iff h).mpr (((required_iff hit).mp m).mono sub)

theorem authorized (h : Exports.AllocatorGrants grants p) (m : q ∈ p.procs) :
    ∃ xs, required p.records (slots q) = .ok xs ∧ ∀ v ∈ xs, v.1.origin ∈ grants := by
  have all : ∃ xs, required p.records (p.procs.flatMap slots) = .ok xs ∧ ∀ v ∈ xs, v.1.origin ∈ grants := by
    unfold required
    cases sel : StorageAllocator.required? p.records with
    | none => exact ⟨[],rfl,by simp⟩
    | some f => exact h f sel
  obtain ⟨xs,got,trust⟩ := all
  have sub : slots q ⊆ p.procs.flatMap slots := fun {_} h => List.mem_flatMap.mpr ⟨q,m,h⟩
  obtain ⟨ys,hit,used⟩ := subset sub got
  exact ⟨ys,hit,fun v mem => trust v (used mem)⟩

/-- The host grants covering a program authorize every resident needed
    through the slot types of any of its workers. -/
theorem trusted (allowed : Exports.AllocatorGrants grants p) (m : q ∈ p.procs)
    (needed : Owns p.records (slots q) r a) : r.origin ∈ grants := by
  obtain ⟨_,required,trust⟩ := authorized allowed m
  exact trust (r,a) ((required_iff required).mpr needed)

end ViveProofs.Packages.Storage
