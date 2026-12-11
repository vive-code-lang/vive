-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import ViveProofs.Packages.Owners

/-! VC-017. A package may call a prebuilt worker with no Vive body. Its
    archive lists links to other symbols. Local definitions cut those paths,
    including paths that enter a cycle or meet at a shared dependency. -/
namespace ViveProofs.Packages.Objects
open Vive.Core Vive.Compiler.Package Vive.Analysis.Reachable

variable {byName : Std.HashMap String CheckedProc} {objects : Std.HashMap String (List String)}
  {workers : Std.HashSet String}

/-- Symbols named by an installed object in this link. -/
inductive Reference (byName : Std.HashMap String CheckedProc) (workers : Std.HashSet String)
    (objects : Std.HashMap String (List String)) : String → Prop
  | entry {name : String} {q : CheckedProc} {w : LinkedCall} (found : byName[name]? = some q) (provider : q.decl.nativeLeaf = some (.linked w)) :
      Reference byName workers objects w.symbol
  | call {targets : List String} (parent : Reference byName workers objects name) (installed : name ∉ workers)
      (row : objects[name]? = some targets) (site : child ∈ targets) :
      Reference byName workers objects child

private theorem seed :
    n ∈ linkedObjects byName ↔ ∃ (name : String) (q : CheckedProc) (w : LinkedCall), byName[name]? = some q ∧
      q.decl.nativeLeaf = some (.linked w) ∧ w.symbol = n := by
  let symbol := fun p : String × CheckedProc => installedSymbol? p.2
  have roots : linkedObjects byName = (byName.toList.filterMap symbol).reverse := by
    rw [linkedObjects, Std.HashMap.fold_eq_foldl_toList]
    calc
      _ = (byName.toList.filterMap symbol).foldl (fun ns n => n :: ns) [] := by
        rw [List.foldl_filterMap]
        congr 1
        funext acc pair
        dsimp [symbol]
        cases installedSymbol? pair.snd <;> rfl
      _ = _ := by rw [List.foldl_eq_foldr_reverse]; simp
  rw [roots, List.mem_reverse, List.mem_filterMap]
  constructor
  · rintro ⟨⟨name,q⟩,member,picked⟩
    dsimp [symbol,installedSymbol?] at picked
    split at picked
    · rename_i w h
      exact ⟨name,q,w,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp member,h,Option.some.inj picked⟩
    · contradiction
  · rintro ⟨name,q,w,member,found,rfl⟩
    exact ⟨(name,q),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr member, by simp [symbol,installedSymbol?,found]⟩

private theorem edge :
    n ∈ installedCalls workers objects s ↔ s ∉ workers ∧ ∃ ns, objects[s]? = some ns ∧ n ∈ ns := by
  cases inside : workers.contains s <;> cases row : objects[s]? <;>
    simp [installedCalls,inside,Std.HashMap.getD_eq_getD_getElem?,row,Std.HashSet.mem_iff_contains]

private theorem reaches :
    Reach (linkedObjects byName) (fun s => .ok (installedCalls workers objects s)) n ↔
      Reference byName workers objects n := by
  constructor
  · intro h
    induction h with
    | root member =>
      obtain ⟨_,_,_,found,provider,rfl⟩ := seed.mp member
      exact .entry found provider
    | step _ called site ih =>
      cases Except.ok.inj called
      obtain ⟨installed,_,row,child⟩ := edge.mp site
      exact .call ih installed row child
  · intro h
    induction h with
    | entry found provider => exact .root (seed.mpr ⟨_,_,_,found,provider,rfl⟩)
    | call _ installed row child ih => exact .step ih rfl (edge.mpr ⟨installed,_,row,child⟩)

/-- The roots and every target listed in the archive bound the search. -/
private theorem terminates (roots : List String) (workers : Std.HashSet String)
    (objects : Std.HashMap String (List String)) :
    ∃ ns, reachableFromRoots roots (fun n => .ok (installedCalls workers objects n)) = .ok ns := by
  apply admits_iff_finite_solution.mpr
  refine ⟨roots ++ objects.toList.flatMap Prod.snd, fun _ h => List.mem_append_left _ h,?_⟩
  intro n _
  refine ⟨_,rfl,fun c mem => List.mem_append_right _ ?_⟩
  obtain ⟨_,ns,row,child⟩ := edge.mp mem
  exact List.mem_flatMap.mpr ⟨(n,ns),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr row,child⟩

/-- If the producer supplies an object-call index, the package planner
    requires exactly the symbols reachable through it from linked leaves.
    An absent index contributes no additional placement requirements. -/
theorem nativeReferences_exact :
    n ∈ nativeReferences byName workers objects ↔
      objects.isEmpty = false ∧ Reference byName workers objects n := by
  obtain ⟨_,ran⟩ := terminates (linkedObjects byName) workers objects
  cases empty : objects.isEmpty
  · simp only [nativeReferences, empty, Bool.false_eq_true, ↓reduceIte, ran,
      Except.toOption, Option.getD_some, Std.HashSet.mem_iff_contains,
      Std.HashSet.contains_ofList, List.contains_iff_mem, true_and]
    exact ((reachableFromRoots_exact ran).2.1 n).trans reaches
  · simp [nativeReferences,empty]

theorem hostCounts_exact [BEq α] [Hashable α] [LawfulBEq α] (hosts : List α) (n : α) :
    (hostCounts hosts).getD n 0 = hosts.count n := by
  let add := fun (s : Std.HashMap α Nat) x => s.insert x (s.getD x 0 + 1)
  have aux (xs : List α) (s : Std.HashMap α Nat) :
      (xs.foldl add s).getD n 0 = s.getD n 0 + xs.count n := by
    induction xs generalizing s with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons, ih, List.count_cons]
      by_cases h : x = n <;> simp [add, Std.HashMap.getD_insert, h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  simpa only [hostCounts, add, Std.HashMap.getD_empty, Nat.zero_add] using aux hosts {}

private theorem needed {ws exports : List String} :
    ((nativeReferences byName (.ofList ws) objects).insertMany exports).contains name = true ↔
      name ∈ exports ∨ (objects.isEmpty = false ∧ Reference byName (.ofList ws) objects name) := by
  rw [←Std.HashSet.mem_iff_contains, Std.HashSet.mem_insertMany_list, List.contains_iff_mem,
    nativeReferences_exact, or_comm]

def groups (byName : Std.HashMap String CheckedProc) (workers exports hosts : List String)
    (objects : Std.HashMap String (List String)) (closed : Bool)
    (deps : CheckedProc → List String) : List String :=
  objectGroups byName workers ((nativeReferences byName (.ofList workers) objects).insertMany exports)
    (hostCounts hosts) (workerOwners byName workers (.ofList workers) deps) closed

/-- Each proposed boundary, including the sole worker of a host, starts a group. -/
theorem groups_exact {ws : List String} (found : byName[name]? = some (q : CheckedProc)) :
    name ∈ groups byName ws exports hosts objects closed deps ↔
      name ∈ ws ∧ (name ∈ exports ∨
        (objects.isEmpty = false ∧ Reference byName (.ofList ws) objects name) ∨
        name ∈ hosts ∨ (closed = false ∧ q.decl.isPrivate = false) ∨
        (¬∃ x, Owners.Caller ws (fun n => deps byName[n]!) x name) ∨
        Owners.Shared ws (fun n => deps byName[n]!) name) := by
  have proc : byName[name]! = q := by rw [Std.HashMap.getElem!_eq_get!_getElem?,found]; rfl
  simp only [groups, objectGroups, List.mem_filter, Bool.or_eq_true, needed, hostCounts_exact,
    proc, Owners.claimed_iff, Owners.shared_iff]
  generalize (workerOwners byName ws (Std.HashSet.ofList ws) deps).getD name .missing = owner
  cases owner <;> simp [List.count_eq_zero, or_assoc]

/-- Separately materialize a requested symbol or an object required by an
    archive. Eligible hosts share their worker with another host or caller.
    Private workers with several callers can belong to a single group. -/
def Separate (byName : Std.HashMap String CheckedProc) (workers exports hosts : List String)
    (objects : Std.HashMap String (List String)) (closed : Bool)
    (deps : CheckedProc → List String) (name : String) (q : CheckedProc) : Prop :=
  let children := fun n : String => deps byName[n]!
  let called := ∃ caller, Owners.Caller workers children caller name
  let localGroup := ∃ owner, Owners.Owns (groups byName workers exports hosts objects closed deps)
    children name (.one owner)
  name ∈ exports ∨
  (objects.isEmpty = false ∧ Reference byName (.ofList workers) objects name) ∨
  1 < hosts.count name ∨
  (hosts.count name = 1 ∧ called) ∨
  (hosts.count name = 0 ∧ ((closed = false ∧ q.decl.isPrivate = false) ∨ ¬called ∨
    (Owners.Shared workers children name ∧ (q.decl.isPrivate = false ∨ ¬localGroup))))

/-- Exact placement in the full plan, before a sliced request selects a
    subset of these boundaries and before optional loop body imports. -/
theorem objectRoots_exact {ws : List String} (found : byName[name]? = some (q : CheckedProc)) :
    name ∈ objectRoots byName ws exports hosts deps objects closed ↔
      name ∈ ws ∧ Separate byName ws exports hosts objects closed deps name q := by
  have proc : byName[name]! = q := by rw [Std.HashMap.getElem!_eq_get!_getElem?,found]; rfl
  let group := groups byName ws exports hosts objects closed deps
  have same : (groupOwners byName ws ((nativeReferences byName (.ofList ws) objects).insertMany exports)
      (hostCounts hosts) (workerOwners byName ws (.ofList ws) deps) closed deps).get =
      workerOwners byName group (.ofList group) deps := rfl
  simp only [objectRoots, same, List.mem_filter, Bool.or_eq_true, needed, hostCounts_exact, Separate,
    proc, Owners.claimed_iff, Owners.shared_iff, ←Owners.workerOwners_iff]
  generalize (workerOwners byName group (Std.HashSet.ofList group) deps).getD name .missing = parent
  generalize (workerOwners byName ws (Std.HashSet.ofList ws) deps).getD name .missing = owner
  rcases hosts.count name with _|_|c
  · cases owner <;> cases parent <;> simp [or_assoc]
    cases closed <;> simp
  · cases owner <;> simp [or_assoc]
  · simp [or_assoc]

/-- A source worker called by a prebuilt object always remains separately
    linkable, even when it is private and has exactly one source caller. -/
theorem materialized {ws : List String} (found : byName[name]? = some (q : CheckedProc))
    (worker : name ∈ ws) (index : objects.isEmpty = false)
    (ref : Reference byName (.ofList ws) objects name) :
    name ∈ objectRoots byName ws exports hosts deps objects closed :=
  (objectRoots_exact found).mpr ⟨worker, .inr (.inl ⟨index,ref⟩)⟩

end ViveProofs.Packages.Objects
