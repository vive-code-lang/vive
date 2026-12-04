-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Export.Equations
import Vive.Surface.Export

/-! Index generation pairs each declaration with its physical call occurrences.
    Bare declaration keys agree with the target reader on direct calls. -/
namespace ViveProofs.Cost.Export

open Vive Vive.Source Vive.Surface.Export

open Surface.CallPlan (analyze)

abbrev physicalCalls (i : Input) := i.frameIndex.physical
def authored (i : Input) := if i.calls.isEmpty then physicalCalls i else i.calls

structure Prepared (i : Input) (g : Graph) : Prop where
  decls : g.decls = i.frameIndex.declarations
  root : i.frameIndex.declarations[i.entry]? = some g.root
  physical : g.physical = analyze (physicalCalls i) i.entry
  source : g.source = analyze (authored i) i.entry

theorem prepares (i : Input) (g : Graph) : buildGraph i = .ok g ↔ Prepared i g := by
  unfold buildGraph
  cases h : i.frameIndex.declarations[i.entry]? with
  | none =>
    constructor
    · intro err; simp [h] at err
    intro ok; have := ok.root; rw [h] at this; contradiction
  | some decl =>
    simp only [h,pure,Except.pure,Except.ok.injEq]
    constructor
    · rintro rfl
      refine ⟨rfl,h,rfl,?_⟩
      cases e : i.calls.isEmpty <;> simp [authored,e]
    rintro ⟨ds,root,phys,src⟩
    cases g
    cases ds
    cases Option.some.inj (h.symm.trans root)
    cases phys
    cases src
    cases e : i.calls.isEmpty <;> simp [authored,e,physicalCalls,analyze]

structure Indexed (i : Index) : Prop where
  edges : ∀ n : String, i.physical[n]? = (i.declarations[n]?).map callsOf
  identity : ∀ (n : String) d, i.declarations[n]? = some d → nameOf d = n

def Bare (index : Index) := ∀ n ∈ index.declarations, Source.Targets.name n = n

private def insert (idx : Index) (d : Declaration) :=
  Index.mk (idx.declarations.insert (nameOf d) d) (idx.physical.insert (nameOf d) (callsOf d))

private theorem index_add (h : Indexed i) (d : Declaration) : Indexed (insert i d) := by
  constructor
  · intro name
    by_cases same : nameOf d = name <;> simp [insert,Std.HashMap.getElem?_insert,same,h.edges]
  intro name decl ok
  by_cases same : nameOf d = name
  · simp [insert,same] at ok
    rwa [←ok]
  apply h.identity
  simpa [insert,Std.HashMap.getElem?_insert,same] using ok

private theorem index_fold (ds : List Declaration) (h : Indexed i) : Indexed (ds.foldl insert i) := by
  induction ds generalizing i with
  | nil => exact h
  | cons x xs ih => exact ih (index_add h x)

theorem indexed (ds : Array Declaration) : Indexed (indexProcedures ds) := by
  change Indexed (ds.foldl insert {})
  rw [←Array.foldl_toList]
  exact index_fold _ ⟨by simp,by simp⟩

theorem input_indexed (i : Input) : Indexed i.prepare.frameIndex := indexed _

theorem indexed_raw {i : Input} (raw : i.index = none) : Indexed i.frameIndex := by
  simp only [Input.frameIndex,raw]; exact indexed _

private theorem unadorned (ds : List Declaration) (h : ∀ d ∈ ds, Source.Targets.name (nameOf d) = nameOf d)
    (idx : Index) (old : Bare idx) : Bare (ds.foldl insert idx) := by
  induction ds generalizing idx with
  | nil => exact old
  | cons d rest ih =>
    obtain ⟨key,more⟩ := List.forall_mem_cons.mp h
    apply ih more
    intro n hit
    change n ∈ idx.declarations.insert (nameOf d) d at hit
    by_cases eq : nameOf d = n
    · cases eq; exact key
    exact old n (by simpa [eq] using hit)

theorem bare {ds : Array Declaration} (h : ∀ d ∈ ds.toList, Source.Targets.name (nameOf d) = nameOf d) :
    Bare (indexProcedures ds) := by
  change Bare (ds.foldl insert {})
  rw [←Array.foldl_toList]
  exact unadorned _ h _ (by simp [Bare])

theorem Indexed.keys (h : Indexed idx) (x : String) : x ∈ idx.physical ↔ x ∈ idx.declarations := by
  rw [Std.HashMap.mem_iff_contains,Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,
    Std.HashMap.contains_eq_isSome_getElem?,h.edges]
  cases idx.declarations[x]? <;> rfl

theorem Prepared.name (p : Prepared i g) (h : Indexed i.frameIndex) : nameOf g.root = i.entry := h.identity _ _ p.root

theorem Prepared.reached (p : Prepared i g) (h : Indexed i.frameIndex) (found : n ∈ g.physical.order.toList) :
    n ∈ i.frameIndex.declarations := by
  rw [p.physical] at found
  rcases CallPlan.domain found with rfl | mem
  · simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,p.root]
  exact (h.keys _).mp mem

private theorem gathered (ls : List Line) (a : Array String) :
    (ls.foldl (fun a l => a ++ (Source.Targets.names l.words).toArray) a).toList =
    a.toList ++ ls.flatMap (fun l => Source.Targets.names l.words) := by
  induction ls generalizing a with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons,ih]

theorem calls_of (d : Declaration) : (callsOf d).toList = d.body.toList.flatMap (fun l => Source.Targets.names l.words) := by
  unfold callsOf; rw [←Array.foldl_toList,gathered]; rfl

theorem direct_target (name_ : Source.Targets.name n = n) (uses : n ∈ direct words) : n ∈ Source.Targets.names words := by
  unfold direct at uses
  split at uses <;> try contradiction
  rename_i key tail h
  rw [Source.Targets.names,h]
  change n ∈ [Source.Targets.name key]
  have eq := List.mem_singleton.mp uses
  rw [←eq,name_]
  exact List.mem_cons_self

theorem Indexed.link (idx : Indexed i) (clean : Source.Targets.name y = y) (x_mem : x ∈ i.declarations) (y_mem : y ∈ i.declarations)
    (called : y ∈ calls (i.declarations.get! x).body.toList) : y ∈ CallPlan.children i.physical x := by
  have fetch : i.declarations[x]? = some (i.declarations.get! x) := by
    cases h : i.declarations[x]?
    · simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,h] at x_mem
    simp [Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_get!_getElem?,h]
  obtain ⟨line,at_,name_⟩ := List.mem_flatMap.mp called
  apply List.mem_filter.mpr
  refine ⟨?_,Std.HashMap.mem_iff_contains.mp ((idx.keys _).mpr y_mem)⟩
  rw [Std.HashMap.getD_eq_getD_getElem?,idx.edges,fetch]
  change y ∈ (callsOf (i.declarations.get! x)).toList
  rw [calls_of]
  exact List.mem_flatMap.mpr ⟨line,at_,direct_target clean name_⟩

theorem Indexed.child (idx : Indexed i) (clean : Bare i) (x_mem : x ∈ i.declarations) (y_mem : y ∈ i.declarations)
    (called : y ∈ calls (i.declarations.get! x).body.toList) : y ∈ CallPlan.children i.physical x :=
  idx.link (clean _ y_mem) x_mem y_mem called

theorem Prepared.aligned (p : Prepared i g) (idx : Indexed i.frameIndex) (clean : Bare i.frameIndex) :
    Aligned g.decls (physicalCalls i) g.physical.order.toList := by
  intro x hx y hy use_
  rw [p.decls] at use_
  exact idx.child clean (p.reached idx hx) (p.reached idx hy) use_

theorem Prepared.call (p : Prepared i g) (idx : Indexed i.frameIndex) (clean : Bare i.frameIndex)
    (mem : x ∈ g.physical.order.toList) (local_ : y ∈ g.decls) (use_ : y ∈ calls (g.decls.get! x).body.toList) :
    y ∈ g.physical.order.toList := by
  rw [p.decls] at local_ use_
  have e := idx.child clean (p.reached idx mem) local_ use_
  rw [p.physical] at mem ⊢
  exact CallPlan.needs_child mem e

end ViveProofs.Cost.Export
