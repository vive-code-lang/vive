-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Reselection.Preflight

/-! The retained native symbols of an ordinary plan are precisely
    the object names of its source closure. Each such symbol keeps
    its packed body, its feature flags and all ordinary callees. -/
namespace ViveProofs.Packages.Reselection
open Vive.Core Vive.Compiler.Package
open NativeWorkers (Basis)
open Instances (Needed concrete)
open Receipts (source)

def Identified (p : Checked) (ns : List String) (k : String) :=
  ∃ q, Needed p (ns.map concrete) (concrete q.decl.name) ∧ p.procedure q.decl.name = .ok q ∧
    workerSymbol p.records q (concrete q.decl.name) = k

def Kept (l : Placement) (k : String) := k ∈ l.workers.byName

private theorem member_ {w : Workers} {n : String} (hit : w.byName[n]? = some q) : n ∈ w.byName := by
  rw [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,hit]
  rfl

private theorem value {w : Workers} {n : String} (m : n ∈ w.byName) : w.byName[n]? = some w.byName[n]! := by
  have h : w.byName[n]? = some w.byName[n] := Std.HashMap.getElem?_eq_some_getElem
  rw [Std.HashMap.getElem!_eq_get!_getElem?,h]
  rfl

theorem identified (b : Basis p ns trust archive w g prov) (plain : w.named = []) :
    k ∈ w.byName ↔ Identified p ns k := by
  constructor
  · intro v
    have hit := value v
    rw [show w.byName[k]? = w.graph.findProc? k by rw [b.lookup,Typing.Contracts.indexed]] at hit
    obtain ⟨q,m,live,rfl,_⟩ := origin b plain hit
    obtain ⟨need,read⟩ := (original (selected b plain)).mp m
    exact ⟨q,need,read,(assignment b plain m).1.symm⟩
  · rintro ⟨q,need,get,rfl⟩
    have m := (original (selected b plain)).mpr ⟨need,get⟩
    rw [←(assignment b plain m).1]
    exact member_ (lookup b plain m)

theorem Kept.name (h : Layout.Derived l p es trust sums obj pub closed selection) (m : Kept l n) :
    (source l n).decl.name = n := by
  change n ∈ l.workers.byName at m
  obtain ⟨_,_,b⟩ := h.sources
  apply Instances.procedure_name (p := l.workers.graph)
  apply Instances.procedure_iff.mpr
  have eq : l.workers.byName[n]? = some (source l n) := value m
  exact (by rw [←Typing.Contracts.indexed,←b.lookup]; exact eq)

theorem Projection.subset (h : Projection w v) (m : n ∈ v.byName) : n ∈ w.byName := by
  obtain ⟨_,yes,_⟩ := h n _ (value m)
  exact member_ yes

theorem Subgraph.body (s : Subgraph l r) (m : Kept r n) : Receipts.packed l n = Receipts.packed r n := by
  change n ∈ r.workers.byName at m
  obtain ⟨q,yes,body⟩ := s.packed n _ (value m)
  simpa [Receipts.packed,source,Std.HashMap.getElem!_eq_get!_getElem?,yes,m] using body

private theorem calls_mem {q : CheckedProc} (m : n ∈ calls q) : ∃ ts, q.Invokes n ts := by
  unfold calls at m
  cases e : q.callSites <;> rw [e] at m
  · cases m
  obtain ⟨⟨_,ts⟩,hit,rfl⟩ := List.mem_map.mp m
  exact ⟨ts,(CheckedProc.callSites_iff e).mp hit⟩

theorem closed (b : Basis p ns trust archive w g prov) (plain : w.named = []) (mono : Resolution.Concrete p)
    (m : n ∈ w.byName) (s : k ∈ calls w.byName[n]!) : k ∈ w.byName := by
  obtain ⟨q,need,read,sym⟩ := (identified b plain).mp m
  have keep := selected b plain
  have live := (original keep).mpr ⟨need,read⟩
  rw [←sym,←(assignment b plain live).1,indexed b plain live,Rebase.body,Rebase.calls_eq] at s
  obtain ⟨v,call_,rfl⟩ := List.mem_map.mp s
  obtain ⟨_,path⟩ := calls_mem call_
  have reaches := Needed.call need (call keep mono need read path).2.2
  obtain ⟨_,target,mem,_,key⟩ := known keep reaches
  change target.decl.name = v at key
  rw [←key,(assignment b plain mem).2]
  exact member_ (lookup b plain mem)

def Covers (p : Checked) (s : Selection) :=
  ∀ n ∈ s.boundaries, n ∈ s.selected → Identified p s.roots n

theorem covers_iff (h : Layout.Derived r p es trust sums obj pub mode (some s)) (plain : r.workers.named = []) :
    Receipts.Available r s ↔ Covers p s := by
  obtain ⟨_,_,b⟩ := h.sources
  simp only [Receipts.Available,Covers,identified b plain]
  rfl

/-- At a retained worker, export aliases resolve identically even if
    the smaller graph omits unrelated roots. -/
theorem binding_key (h : Layout.Derived l p es trust sums obj pub mode sel)
    (plain : l.workers.named = []) (kept : Kept l n) (key : String) :
    l.workers.index.concrete[key]? = some n ↔
      ∃ q, p.findProc? key = some q ∧ workerSymbol p.records q (concrete key) = n := by
  obtain ⟨_,_,b⟩ := h.sources
  constructor
  · intro hit
    have present : key ∈ l.workers.index.concrete := by
      rw [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,hit]; rfl
    obtain ⟨_,q,_,get,symbol,_⟩ := b.binding_origin present
    exact ⟨q,get,by rw [←symbol,Workers.root,Std.HashMap.getElem!_eq_get!_getElem?,hit]; rfl⟩
  · rintro ⟨q,get,id⟩
    obtain ⟨v,need,_,sym⟩ := (identified b plain).mp kept
    have name : v.decl.name = key := (Symbol.exact_iff.mp (sym.trans id.symm)).2.1
    rw [name] at need
    have present := (available b plain).mpr ((reads_iff b plain).mpr need)
    obtain ⟨_,q',_,found,symbol,_⟩ := b.binding_origin present
    cases Option.some.inj (found.symm.trans get)
    rw [←id,←symbol,Workers.root,Std.HashMap.getElem!_eq_get!_getElem?,
      show l.workers.index.concrete[key]? = some l.workers.index.concrete[key] from Std.HashMap.getElem?_eq_some_getElem]
    rfl

private theorem add_frame (w : Workers) (xs : Std.HashMap String (List String)) (e : Export) (n : String) :
    (w.addBoundEntry xs e).getD n [] =
      if (e.host && e.boundCall) ∧ w.index.concrete[e.name]? = some n then
        e.symbol :: xs.getD n [] else xs.getD n [] := by
  unfold Workers.addBoundEntry
  by_cases use : (e.host && e.boundCall) = true
  · cases h : w.index.concrete[e.name]? with
    | none => simp [use]
    | some k =>
      by_cases same : k = n
      · simp [use,same]
      · simp [use,Std.HashMap.getD_insert,same,Ne.symm same]
  · simp [use]

private theorem frames (l r : Workers) (es : List Export) (n : String)
    (same : ∀ k : String, l.index.concrete[k]? = some n ↔ r.index.concrete[k]? = some n)
    (a b : Std.HashMap String (List String)) (initial : a.getD n [] = b.getD n []) :
    (es.foldl l.addBoundEntry a).getD n [] = (es.foldl r.addBoundEntry b).getD n [] := by
  induction es generalizing a b with
  | nil => exact initial
  | cons e es ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [add_frame,same,initial]

variable (old : Layout.Derived l p es trust sums obj pub mode prior) (plain : l.workers.named = [])
    (next : Layout.Derived r p es trust sums obj pub mode sel) (small : Subgraph l r)
    (mono : Resolution.Concrete p)
include old plain next small

omit old plain next small in
private theorem schema (b : Basis p ns trusted saved w g prov) (v : w.named = []) :
    w.graph.records = p.records ∧ (p.residentEdits = [] → w.graph.residentEdits = []) := by
  rw [b.renamed]
  have h := (KeyLower.sourceGraphWith_results (search (selected b v))).1
  constructor
  · have eq := congrArg Checked.records h
    exact eq
  · intro none
    rw [WorkerIndex.rename,h]
    simp [none]

theorem records : l.workers.graph.records = r.workers.graph.records := by
  obtain ⟨_,_,a⟩ := old.sources
  obtain ⟨_,_,b⟩ := next.sources
  exact (schema a plain).1.trans (schema b small.reused).1.symm

theorem residents (off : p.residentEdits = []) :
    l.workers.graph.residentEdits = [] ∧ r.workers.graph.residentEdits = [] := by
  obtain ⟨_,_,a⟩ := old.sources
  obtain ⟨_,_,b⟩ := next.sources
  exact ⟨(schema a plain).2 off,(schema b small.reused).2 off⟩

include mono in
theorem flags (m : Kept r n) : l.convention.flags.getD n 0 = r.convention.flags.getD n 0 := by
  obtain ⟨_,_,b⟩ := next.sources
  obtain ⟨q,live,read,rfl⟩ := (identified b small.reused).mp m
  have k := (reads_iff b small.reused).mpr live
  have mem := (original (selected b small.reused)).mpr ⟨live,read⟩
  rw [old.convention.flags,next.convention.flags,←(assignment b small.reused mem).1]
  obtain ⟨same,env,_⟩ := preserved old.prepared plain next.prepared small.reused mono (small.contained k) k
  rw [same] at env
  exact env

include mono in
theorem child (off : p.residentEdits = []) (m : Kept r n) (via : k ∈ l.dependencies (source l n)) : Kept r k := by
  have res := (residents old plain next small off).1
  have same : calls (source l n) = calls (source r n) := by
    unfold calls
    rw [Receipts.sites (small.body m)]
  simp [old.deps,Layout.deps,dependencies,res,same] at via
  obtain ⟨_,_,b⟩ := next.sources
  exact closed b small.reused mono m via

include mono in
theorem policy (shared : Slice.Equivalent l.convention.bankRoots r.convention.bankRoots) (m : Kept r n) :
    Receipts.Policy l r n := by
  have f : l.convention.fresh n = r.convention.fresh n := by
    apply Bool.eq_iff_iff.mpr
    rw [old.fresh,next.fresh,shared n]
  have env := flags old plain next small mono m
  have decl : l.workers.byName[n]!.decl = r.workers.byName[n]!.decl :=
    Receipts.declaration (small.body m)
  have matched := fun k => (binding_key old plain (small.packed.subset m) k).trans
    (binding_key next small.reused m k).symm
  have frame := frames l.workers r.workers es n matched {} {} rfl
  refine ⟨?_,f,?_⟩
  · simp only [Placement.framesFor,old.boundEntries,next.boundEntries,decl,env,frame]
  · simp only [Convention.runtime,Convention.banked,f,env]

include mono in
theorem host (e : Export) (seen : Plans.Selected es sel e) :
    HostRecipe.root l e = HostRecipe.root r e ∧ Kept r (HostRecipe.root l e) := by
  obtain ⟨_,_,b⟩ := next.sources
  have need := ((host_admission b small.reused mono).mp next.hosts).1 _ seen
  have k := (reads_iff b small.reused).mpr need
  have same := (preserved old.prepared plain next.prepared small.reused mono (small.contained k) k).1
  obtain ⟨_,q,mem,_,key⟩ := known (selected b small.reused) need
  refine ⟨same,?_⟩
  change q.decl.name = e.name at key
  change l.workers.root e.name ∈ r.workers.byName
  rw [same,←key]
  exact member_ (lookup b small.reused mem)

end ViveProofs.Packages.Reselection
