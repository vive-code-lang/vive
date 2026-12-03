-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Symbol.Nominal
import ViveProofs.Packages.Plans

/-! Reverse lookups in the native worker table identify a source
    member of the request. A concrete root always recovers its exact
    binding, even in a specialized graph with generated helpers. -/
namespace ViveProofs.Packages
open Vive.Core Vive.Compiler.Package
open Instances (concrete workerName)

namespace WorkerTable

theorem Table.origin (h : Table archive xs t) (key : t.instances[n]? = some i) :
    ∃ a ∈ xs, a.symbol = n ∧ a.instance_ = i := by
  rw [h.origins,pick] at key
  cases f : xs.reverse.find? (symbol n) with
  | none => rw [f] at key; contradiction
  | some v =>
    rw [f] at key
    have name : v.symbol = n := by simpa [symbol] using List.find?_some f
    exact ⟨v,List.mem_reverse.mp (List.mem_of_find?_eq_some f),name,Option.some.inj key⟩

theorem Table.indexed (h : Table archive xs t) (m : a ∈ xs) : ∃ i, t.instances[a.symbol]? = some i := by
  rw [h.origins,pick]
  apply Option.isSome_iff_exists.mp
  simp [symbol]
  exact ⟨a,m,rfl⟩

theorem Table.providers_eq (h : Table archive xs index) (ma : a ∈ xs)
    (same : ∀ b ∈ xs, b.symbol = a.symbol → b.providers = a.providers) :
    index.bindings.getD a.symbol [] = a.providers := by
  rw [Std.HashMap.getD_eq_getD_getElem?,h.providers,pick]
  cases found : xs.reverse.find? (overrides a.symbol) with
  | some b =>
    have hit := List.find?_some found
    simp only [overrides,Bool.and_eq_true,beq_iff_eq] at hit
    exact same b (List.mem_reverse.mp (List.mem_of_find?_eq_some found)) hit.2
  | none =>
    have reject := (List.find?_eq_none.mp found) a (List.mem_reverse.mpr ma)
    simp [overrides] at reject
    exact reject.symm

end WorkerTable

namespace NativeWorkers.Basis
variable (h : Basis p roots trust archive w g providers)
include h

theorem source_key (hit : w.index.instances[n]? = some i) :
    Instances.Needed p (roots.map concrete) i ∧ ∃ owner selected, p.findProc? i.name = some owner ∧
      n = workerSymbol p.records owner i (if i.types.isEmpty then [] else selected) := by
  obtain ⟨a,m,rfl,rfl⟩ := h.table.origin hit
  obtain ⟨body,get,eq⟩ := (h.origin m).identity
  exact ⟨(h.origin m).instance_,body,a.providers,get,eq⟩

theorem reverse (key : a ∈ assignments p g w.named providers) :
    ∃ i, w.index.instances[a.symbol]? = some i ∧ i.name = a.instance_.name ∧ i.types.isEmpty = a.instance_.types.isEmpty := by
  obtain ⟨i,get⟩ := h.table.indexed key
  obtain ⟨_,_,src,_,id⟩ := h.source_key get
  obtain ⟨owner,_,eq⟩ := (h.origin key).identity
  exact ⟨i,get,Symbol.kinds (id.symm.trans eq)⟩

omit h in
def Recoverable (xs : List Assignment) (a : Assignment) :=
  ∀ b ∈ xs, b.symbol = a.symbol → b.instance_ = a.instance_

theorem concrete_identity (m : a ∈ assignments p g w.named providers) (empty : a.instance_.types = []) :
    Recoverable (assignments p g w.named providers) a := by
  intro b mb key
  obtain ⟨_,_,xa⟩ := (h.origin m).identity
  obtain ⟨_,_,xb⟩ := (h.origin mb).identity
  obtain ⟨name,mode⟩ := Symbol.kinds (xb.symm.trans (key.trans xa))
  have none_ : b.instance_.types = [] := by simpa [empty] using mode
  cases i : a.instance_; cases j : b.instance_; simp_all

theorem typed_identity (m : a ∈ assignments p g w.named providers)
    (forms : ∀ i, Instances.Needed p (roots.map concrete) i → i.name = a.instance_.name →
      i.types.length = a.instance_.types.length ∧ Symbol.Labels i.types a.instance_.types) :
    Recoverable (assignments p g w.named providers) a := by
  intro b mb key
  obtain ⟨_,_,xa⟩ := (h.origin m).identity
  obtain ⟨_,_,xb⟩ := (h.origin mb).identity
  have names := xb.symm.trans (key.trans xa)
  obtain ⟨arity,valid⟩ := forms _ (h.origin mb).instance_ (Symbol.kinds names).1
  exact ((Symbol.typed arity valid).mp names).2.1

theorem binding (ma : a ∈ assignments p g w.named providers) (aligned : Recoverable (assignments p g w.named providers) a) :
    w.index.instances[a.symbol]? = some a.instance_ ∧ w.index.bindings.getD a.symbol [] = a.providers := by
  constructor
  · obtain ⟨i,found⟩ := h.table.indexed ma
    obtain ⟨b,m,eq,rfl⟩ := h.table.origin found
    rw [found,aligned _ m eq]
  · apply h.table.providers_eq ma
    intro b m label
    have local_ := (h.same (h.origin m).index (h.origin ma).index).mpr (aligned _ m label)
    rw [(h.origin m).providers,(h.origin ma).providers,local_]

theorem root_binding (asked : n ∈ roots) :
    w.index.instances[w.root n]? = some (concrete n) ∧
      (∀ key, key ∈ w.index.bindings.getD (w.root n) [] ↔ Providers.Requires p w.named (workerName w.named n) key) := by
  obtain ⟨a,m,eq,inst⟩ := h.localRoot asked
  obtain ⟨_,_,_,_,target,_⟩ := h.root asked
  have identity := h.concrete_identity m (by rw [inst]; rfl)
  have entry := h.binding m identity
  rw [target,←eq,h.change m,entry.1,entry.2,inst]
  exact ⟨rfl,(h.origin m).bindings⟩

end NativeWorkers.Basis

namespace Plans.Certificate
variable (h : Certificate p es trusted opts objects archive closed selection out l ws hs)
include h

/-- Every node classified as a concrete procedure has the advertised
    source binding. The source occurrence is in the plan's read list. -/
theorem concrete_node {row : Node} (node : (n,row) ∈ out.nodes) (bound : row.concrete) :
    ∃ name src, row.source = some name ∧ name ∈ out.reads ∧ p.findProc? name = some src ∧
      n = workerSymbol p.records src (concrete name) := by
  rw [h.units.nodes,h.layout.node] at node
  obtain ⟨body,_,rfl,rfl⟩ := node
  obtain ⟨_,_,src⟩ := h.layout.sources
  let sym := body.decl.name
  change (l.workers.index.instances[sym]?).any (·.types.isEmpty) at bound
  cases key : l.workers.index.instances[sym]? with
  | none => rw [key] at bound; contradiction
  | some i =>
    rw [key] at bound
    obtain ⟨name,types⟩ := i
    have none_ : types = [] := by simpa using bound
    subst types
    obtain ⟨inside,owner,_,find,eq⟩ := src.source_key key
    refine ⟨name,owner,?_,?_,find,eq⟩
    · change (l.workers.index.instances[sym]?).map (·.name) = _
      rw [key]; rfl
    · rw [h.units.sources,src.reads_iff]
      exact ⟨_,inside,rfl⟩

/-- The full source roots always supply concrete anchors for later
    incremental requests in the materialized native graph. -/
theorem anchor (used : n ∈ rootsFor selection es) :
    ∃ row, (l.workers.root n,row) ∈ out.nodes ∧ row.source = some n ∧ row.concrete := by
  obtain ⟨_,_,src⟩ := h.layout.sources
  have key := (src.root_binding used).1
  obtain ⟨_,q,_,_,_,read⟩ := src.root used
  rw [src.lookup,Typing.Contracts.indexed,Checked.findProc?_eq] at read
  have label : q.decl.name = l.workers.root n := by simpa using List.find?_some read
  have mem := List.mem_of_find?_eq_some read
  rw [h.units.nodes]
  refine ⟨_,h.layout.node.mpr ⟨q,mem,label,rfl⟩,?_,?_⟩ <;> simp [Vive.Compiler.Package.describe,label,key,concrete]

theorem anchor_providers (used : n ∈ rootsFor selection es) {row : Node} (node : (l.workers.root n,row) ∈ out.nodes) :
    row.source = some n ∧ row.concrete ∧
      (∀ k, k ∈ row.providers ↔ Providers.Requires p l.workers.named (workerName l.workers.named n) k) := by
  obtain ⟨_,_,src⟩ := h.layout.sources
  obtain ⟨found,bind⟩ := src.root_binding used
  rw [h.units.nodes,h.layout.node] at node
  obtain ⟨q,_,name,rfl⟩ := node
  simpa [Vive.Compiler.Package.describe,name,found,concrete] using bind

end Plans.Certificate
end ViveProofs.Packages
