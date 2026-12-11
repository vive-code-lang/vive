-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Reselection.Portion

/-! Every body and boundary recorded by the unoptimized planner
    is in the selected native inventory if the unit's root is.
    Inline host headers include their dependency closure. -/
namespace ViveProofs.Packages.Reselection
open Vive.Core Vive.Compiler.Package
open Receipts (source)
open HostRecipe (root)

def Inside (l : Placement) (u : UnitReads) := ∀ n, n ∈ u.bodies ∨ n ∈ u.boundaries → Kept l n

def Follows (l r : Placement) := ∀ n, Kept r n → ∀ k ∈ l.dependencies (source l n), Kept r k

variable {l r : Placement} {o : RecipeOptions}

theorem Follows.worker (flow : Follows l r) (off : o.optimize = false)
    (m : Kept r seed) (need : WorkerRecipe.Needed l o seed k) : Kept r k := by
  induction need with
  | root => exact m
  | call _ step ih =>
    apply flow _ ih
    simpa [Contents.localBody,Contents.included,off,source] using step.2

theorem Follows.header (flow : Follows l r) (m : Kept r (root l e)) (need : HostRecipe.Needed l e k) : Kept r k := by
  induction need with
  | root h => rw [List.mem_singleton.mp h]; exact m
  | step _ call_ v ih =>
    cases call_
    unfold Placement.headerTargets at v
    split at v
    · cases v
    · exact flow _ ih _ v

theorem Inside.worker (flow : Follows l r) (off : o.optimize = false)
    (start : Kept r seed) (made : WorkerRecipe.Certificate l o seed v u order) : Inside r u := by
  intro n m
  rcases m with m|m
  · rcases (made.reads n).mp m with (pre | table) | ⟨k,path,read⟩
    · simp [WorkerRecipe.examined,Placement.copies,off] at pre
    · clear m
      induction table with
      | root t => exact flow.worker off start ((made.closure.exact _).mp (WorkerRecipe.tableRoot t))
      | step _ hit m ih => cases hit; exact flow _ ih _ m
    have eq : n = k := by
      rw [Receipts.shape] at read
      split at read
      · exact read.2
      · simpa [Contents.Read,Receipts.localRow,Contents.included,off] using read
    rw [eq]
    exact flow.worker off start path
  · exact flow.worker off start ((made.boundaries n).mp m).1

def NamesMatch (l : Placement) := ∀ e n, Kept l n → (HostRecipe.included l e n).decl.name = n

theorem Kept.headerName (h : Layout.Derived l p es trust sums obj pub mode sel) : NamesMatch l :=
  fun _ _ m => (HostRecipe.included_name h).trans (m.name h)

theorem Inside.host (flow : Follows l r) (sg : Subgraph l r) (names : NamesMatch l) (off : o.optimize = false)
    (start : Kept r (root l e)) (made : HostRecipe.Certificate l o e v u) : Inside r u := by
  have m := made.contents
  split at m
  · obtain ⟨_,_,h,_⟩ := m
    exact .worker flow off start h
  have included {b} (read : b ∈ v.inlineBodies) : Kept r b.decl.name := by
    by_cases inline : e.headerInline
    · obtain ⟨k,path,rfl⟩ := ((made.header.inlined inline).2 _).mp read
      have inside := flow.header start path
      rw [names _ k (sg.packed.subset inside)]
      exact inside
    · have empty : v.inlineBodies = [] := by simpa [HostRecipe.Header,inline] using made.header
      simp [empty] at read
  rintro n (h | h)
  · rw [m.reads] at h
    split at h
    · obtain ⟨_,read,rfl⟩ := List.mem_map.mp h
      exact included read
    split at h
    · cases h
    · rw [List.mem_singleton.mp h]; exact start
  · rw [m.boundaries] at h
    rcases List.mem_append.mp h with h | h
    · split at h
      · rw [List.mem_singleton.mp h]; exact start
      · cases h
    · obtain ⟨_,read,rfl,_⟩ := HostRecipe.headerLinks_iff.mp h
      exact included read

variable (old : Plans.Certificate p es trust ⟨o,obj,pub,mode,none⟩ out l ws hs)
    (plain : l.workers.named = []) (next : Layout.Derived r p es trust o.summaries obj pub mode (some s))
    (small : Subgraph l r) (mono : Resolution.Concrete p)
include old next

theorem boundaries (set_ : Slice.Equivalent s.boundaries (Slice.objectNames out)) (m : Kept r n) :
    l.boundaries.contains n = r.boundaries.contains n := by
  apply Bool.eq_iff_iff.mpr
  rw [←Std.HashSet.mem_iff_contains,←Std.HashSet.mem_iff_contains,next.boundary,old.layout.boundary]
  have eq := (set_ n).trans (Receipts.listed old n)
  constructor
  · intro c
    have key := eq.mpr (old.layout.selected.mpr ⟨c,by trivial⟩)
    change n ∈ r.workers.byName at m
    exact ⟨r.workers.byName[n],Std.HashMap.getElem?_eq_some_getElem,key⟩
  · rintro ⟨_,_,k⟩
    exact (old.layout.selected.mp (eq.mp k)).1

theorem bankRoots (set_ : Slice.Equivalent s.bankRoots out.bankRoots) :
    Slice.Equivalent l.convention.bankRoots r.convention.bankRoots := by
  intro n
  rw [←old.units.banks,←set_ n,next.required]
  rfl

omit old next in
theorem requested (in_ : e ∈ l.hosts es) (chosen : e.symbol ∈ s.selected) : Plans.Selected es (some s) e := by
  obtain ⟨mem,both⟩ := List.mem_filter.mp in_
  exact ⟨mem,(Bool.and_eq_true_iff.mp both).1,chosen⟩

include plain small mono

theorem follows (raw : p.residentEdits = []) : Follows l r :=
  fun _ m _ step => child old.layout plain next small mono raw m step

theorem hostRoot (in_ : e ∈ l.hosts es) (chosen : e.symbol ∈ s.selected) :
    root l e = root r e ∧ Kept r (root l e) :=
  host old.layout plain next small mono _ (requested in_ chosen)

omit plain small mono next in
theorem start (set_ : Slice.Equivalent s.boundaries (Slice.objectNames out)) (covers : Receipts.Available r s)
    (chosen : n ∈ s.selected) (present : n ∈ l.entries) : Kept r n :=
  covers n ((set_ n).mpr ((Receipts.listed old n).mpr present)) chosen

theorem inside (raw : p.residentEdits = []) (off : o.optimize = false)
    (set_ : Slice.Equivalent s.boundaries (Slice.objectNames out)) (covers : Receipts.Available r s)
    (chosen : n ∈ s.selected) (receipt : (n,u) ∈ out.uses) : Inside r u := by
  rw [old.units.uses] at receipt
  obtain ⟨⟨v,t⟩,entries,eq⟩ := List.mem_map.mp receipt
  cases eq
  change v.symbol ∈ s.selected at chosen
  have flow := follows old plain next small mono raw
  rcases List.mem_append.mp (List.mem_reverse.mp entries) with w|h
  · obtain ⟨k,site,order,make⟩ := old.units.toProduced.worker w
    rw [make.symbol] at chosen
    exact .worker flow off (start old set_ covers chosen site) make
  · obtain ⟨e,site,make⟩ := old.units.toProduced.host h
    rw [make.symbol] at chosen
    exact .host flow small (Kept.headerName old.layout) off (hostRoot old plain next small mono site chosen).2 make

end ViveProofs.Packages.Reselection
