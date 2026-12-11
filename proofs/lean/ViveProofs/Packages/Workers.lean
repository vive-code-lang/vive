-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Specialization
import ViveProofs.Packages.WorkerIndex
import ViveProofs.Packages.Providers
import ViveProofs.Packages.Rebase

/-! VC-012/017. Selection, authority, provenance and rebasing of the
    concrete workers used by an archive or a host executable. -/
namespace ViveProofs.Packages.NativeWorkers
open Vive.Core Vive.Compiler.Package
open Instances (concrete inventory workerName)
open Providers (Named)

abbrev Bindings := Std.HashMap String (List String)

def assignments (p g : Checked) (named : Named) (providers : Bindings) :=
  g.procs.filterMap (WorkerOrigins.build p named providers).resolve

structure Basis (p : Checked) (roots trusted : List String) (archive : Std.HashSet String)
    (w : Workers) (g : Checked) (providers : Bindings) : Prop where
  selected : p.specializeRoots roots = .ok (g,w.named)
  authorized : Exports.Authorized g trusted
  decisions : selectedProviders p w.named = .ok providers
  indexed : w.index = WorkerIndex.build g (WorkerOrigins.build p w.named providers).resolve archive
  renamed : w.graph = w.index.rename g
  lookup : w.byName = w.graph.proceduresByName

theorem basis (ran : Workers.prepare p roots trusted archive = .ok w) :
    ∃ g providers, Basis p roots trusted archive w g providers := by
  obtain ⟨⟨g,named⟩,selected,more⟩ := Result.bind_ok ran
  obtain ⟨_,foreign,more⟩ := Result.bind_ok more
  obtain ⟨_,native,more⟩ := Result.bind_ok more
  obtain ⟨providers,found,done⟩ := Result.bind_ok more
  cases done
  exact ⟨g,providers,selected,(Exports.authorized_iff _ _).mpr ⟨foreign,native⟩,found,rfl,rfl,rfl⟩

/-- Assignment succeeds precisely when specialization succeeds and its
    selected graph has the required host grants. -/
theorem prepare_iff (p : Checked) (roots trusted : List String) (archive : Std.HashSet String) :
    (∃ w, Workers.prepare p roots trusted archive = .ok w) ↔
      ∃ g named, p.specializeRoots roots = .ok (g,named) ∧ Exports.Authorized g trusted := by
  constructor
  · rintro ⟨w,ran⟩
    obtain ⟨g,_,facts⟩ := basis ran
    exact ⟨g,w.named,facts.selected,facts.authorized⟩
  · rintro ⟨g,named,hit,ok⟩
    obtain ⟨foreign,native⟩ := (Exports.authorized_iff _ _).mp ok
    obtain ⟨_,pick,_⟩ := Providers.native hit
    simp only [Workers.prepare,hit,foreign,native,pick,bind,Except.bind]
    exact ⟨_,rfl⟩

theorem rename_authorized (index : WorkerIndex) (h : Exports.Authorized g permits) :
    Exports.Authorized (index.rename g) permits := by
  constructor
  · intro q mem
    obtain ⟨s,m,rfl⟩ := List.mem_map.mp mem
    exact h.foreign s m
  · intro f get
    have slots : (index.rename g).procs.flatMap Storage.slots = g.procs.flatMap Storage.slots := by
      simp only [WorkerIndex.rename,List.flatMap_map]
      rfl
    obtain ⟨ys,ok,allowed⟩ := h.storage f get
    refine ⟨ys,?_,allowed⟩
    change f ((index.rename g).procs.flatMap Storage.slots) = .ok ys
    rw [slots]
    exact ok
  · intro q mem
    obtain ⟨s,m,rfl⟩ := List.mem_map.mp mem
    exact h.leaves s m

def Identifies (named : Named) (n : String) (i : ProcInstance) :=
  (named = [] ∧ i = concrete n) ∨ (i,n) ∈ named

private theorem fromName_iff (unique : (named.map Prod.snd).Nodup) :
    (WorkerOrigins.build p named providers).identify n = some i ↔ Identifies named n i := by
  unfold WorkerOrigins.build WorkerOrigins.identify Identifies
  by_cases eq : named = []
  · simp [eq,eq_comm,concrete]
  · let rows := named.map fun (i,k) => (k,i)
    have distinct : (rows.map Prod.fst).Nodup := by simpa [rows,Function.comp_def] using unique
    simp only [List.isEmpty_iff,eq,↓reduceIte,false_and,false_or]
    rw [table_iff distinct]
    constructor
    · intro hit
      obtain ⟨⟨a,b⟩,m,same⟩ := List.mem_map.mp hit
      cases same; exact m
    · exact fun hit => List.mem_map.mpr ⟨(i,n),hit,rfl⟩

theorem assignment_iff {named : Named} (unique : (named.map Prod.snd).Nodup) :
    (WorkerOrigins.build p named providers).resolve q = some a ↔
      ∃ i original, Identifies named q.decl.name i ∧ p.findProc? i.name = some original ∧
        Assignment.ofDecl p.records providers i original q = a := by
  change ((WorkerOrigins.build p named providers).identify q.decl.name).bind (fun i => (p.proceduresByName[i.name]?).bind fun original =>
    some (Assignment.ofDecl p.records providers i original q)) = some a ↔ _
  simp only [Option.bind_eq_some,Option.some.injEq,fromName_iff unique,Typing.Contracts.indexed,exists_and_left]

/-- One materialized or imported source worker, with its actual selected
    method identities and the emitted symbol's defining declaration. -/
structure Origin (p : Checked) (roots : List String) (g : Checked) (named : Named)
    (prov : Bindings) (a : Assignment) : Prop where
  selected : ∃ q ∈ g.procs, q.decl.name = a.name ∧
    a.materialized = (suppliedLeaf p.records q.decl).isNone ∧ a.handles = Foreign.hostOwners p.records q.decl
  index : Identifies named a.name a.instance_
  instance_ : Instances.Needed p (roots.map concrete) a.instance_
  providers : a.providers = (prov.getD a.name []).mergeSort
  bindings : ∀ k, k ∈ a.providers ↔ Providers.Requires p named a.name k
  identity : ∃ owner, p.findProc? a.instance_.name = some owner ∧
    a.symbol = workerSymbol p.records owner a.instance_ (if a.instance_.types.isEmpty then [] else a.providers)

/-- Recovery of the typed instance at the chosen local symbol. -/
private theorem recover (m : i ∈ named.map Prod.fst) :
    ∃ n, named.lookup i = some n ∧ (i,n) ∈ (named : Named) := by
  cases read : named.lookup i with
  | none =>
    obtain ⟨pair,hit,key⟩ := List.mem_map.mp m
    have bad := List.lookup_eq_none_iff.mp read pair hit
    simp [key] at bad
  | some n =>
    refine ⟨n,rfl,?_⟩
    obtain ⟨l,r,shape,_⟩ := List.lookup_eq_some_iff.mp read
    rw [shape]; simp

private theorem member {g : Checked} (m : q ∈ g.procs) (mark : Identifies named q.decl.name i) :
    i ∈ Instances.inventory g named := by
  rcases mark with ⟨rfl,rfl⟩|hit
  · exact List.mem_map.mpr ⟨q,m,rfl⟩
  · cases named with
    | nil => cases hit
    | cons _ _ => exact List.mem_map.mpr ⟨(i,_),hit,rfl⟩

private theorem find_some (m : ∃ q ∈ (g : Checked).procs, q.decl.name = n) : (g.findProc? n).isSome := by
  simpa [Checked.findProc?_eq] using m

namespace Basis
variable (h : Basis p roots trusted archive w g prov)
include h

theorem inventory : Instances.Inventory p roots g w.named := Instances.native h.selected

theorem grants : Exports.Authorized w.graph trusted := by
  rw [h.renamed]
  exact rename_authorized _ h.authorized

theorem inherited : label ∈ prov.getD name [] ↔ Providers.Requires p w.named name label := by
  obtain ⟨_,ok,have_⟩ := Providers.native h.selected
  cases Except.ok.inj (ok.symm.trans h.decisions)
  exact have_ name label

theorem table : WorkerTable.Table archive (assignments p g w.named prov) w.index := by
  rw [h.indexed]
  exact WorkerTable.built _ _ _

theorem origin (hit : a ∈ assignments p g w.named prov) : Origin p roots g w.named prov a := by
  obtain ⟨q,m,r⟩ := List.mem_filterMap.mp hit
  obtain ⟨i,owner,link,get,rfl⟩ := (assignment_iff h.inventory.symbols).mp r
  refine ⟨⟨q,m,rfl,rfl,rfl⟩,link,(h.inventory.needed _).mp (member m link),rfl,?_,owner,get,rfl⟩
  intro k
  simpa [Assignment.ofDecl] using h.inherited (label := k) (name := q.decl.name)

theorem resolve (hit : q ∈ g.procs) (link : Identifies w.named q.decl.name i) :
    ∃ owner, p.findProc? i.name = some owner ∧
      Assignment.ofDecl p.records prov i owner q ∈ assignments p g w.named prov := by
  obtain ⟨owner,got,_⟩ := (h.inventory.resolved.resolved i (member hit link)).1
  exact ⟨owner,got,List.mem_filterMap.mpr ⟨q,hit,(assignment_iff h.inventory.symbols).mpr ⟨i,owner,link,got,rfl⟩⟩⟩

/-- Both directions of the binding index are functional, including the
    unnumbered graph that reuses its concrete source declarations. -/
theorem same (m : Identifies w.named n i) (k : Identifies w.named a j) : n = a ↔ i = j := by
  constructor
  · rintro rfl
    exact Option.some.inj (((fromName_iff (p := p) (providers := prov) h.inventory.symbols).mpr m).symm.trans
      ((fromName_iff (p := p) (providers := prov) h.inventory.symbols).mpr k))
  · rintro rfl
    cases e : w.named with
    | nil =>
      simp only [Identifies,e,List.not_mem_nil,or_false,true_and] at m k
      exact congrArg ProcInstance.name (m.symm.trans k)
    | cons x xs =>
      have one : (i,n) ∈ w.named := m.resolve_left (by simp [e])
      have two : (i,a) ∈ w.named := k.resolve_left (by simp [e])
      have keys := (Providers.indexed h.selected).distinct
      exact Option.some.inj (((table_iff keys).mpr one).symm.trans ((table_iff keys).mpr two))

private theorem coherent (ma : a ∈ assignments p g w.named prov) (mb : b ∈ assignments p g w.named prov)
    (eq : b.instance_ = a.instance_) : b.symbol = a.symbol := by
  have l := h.origin ma
  have r := h.origin mb
  have local_ := (h.same r.index l.index).mpr eq
  obtain ⟨q,read,ident⟩ := l.identity
  obtain ⟨z,hit,code⟩ := r.identity
  rw [eq,read] at hit
  cases Option.some.inj hit
  rw [code,ident,eq,r.providers,l.providers,local_]

theorem assigned (ma : a ∈ assignments p g w.named prov) : w.index.names[a.name]? = some a.symbol :=
  h.table.assigned ma fun _ mb eq => h.coherent ma mb ((h.same (h.origin mb).index (h.origin ma).index).mp eq)

theorem change (ma : a ∈ assignments p g w.named prov) : w.index.change a.name = a.symbol := by
  unfold WorkerIndex.change
  rw [Std.HashMap.getD_eq_getD_getElem?,h.assigned ma]
  rfl

theorem present (ma : a ∈ assignments p g w.named prov) : w.byName[a.symbol]?.isSome := by
  obtain ⟨q,m,same,_⟩ := (h.origin ma).selected
  rw [h.lookup,Typing.Contracts.indexed]
  apply find_some
  rw [h.renamed]
  refine ⟨renameWorker w.index.change _ q,List.mem_map.mpr ⟨q,m,rfl⟩,?_⟩
  change w.index.change q.decl.name = a.symbol
  rw [same]
  exact h.change ma

theorem definition (m : n ∈ w.index.definitions) : ∃ q, w.byName[n]? = some q := by
  obtain ⟨a,ma,_,rfl⟩ := h.table.definition.mp m
  exact Option.isSome_iff_exists.mp (h.present ma)

theorem generated (n : String) (fresh : ∀ i, ¬ Identifies w.named n i) :
    w.index.change n = n := by
  have missing : n ∉ w.index.names := by
    intro hit
    obtain ⟨a,ma,eq⟩ := h.table.name.mp hit
    exact fresh a.instance_ (eq ▸ (h.origin ma).index)
  simp [WorkerIndex.change,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_eq_none missing]

theorem entry (m : n ∈ roots) : Identifies w.named (workerName w.named n) (concrete n) := by
  have used := (h.inventory.needed _).mpr (Instances.Needed.root (List.mem_map.mpr ⟨n,m,rfl⟩))
  cases eq : w.named with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons a as =>
    rw [eq] at used
    obtain ⟨s,lookup,pair⟩ := recover used
    right
    simpa [workerName,lookup] using pair

theorem localRoot (m : n ∈ roots) :
    ∃ a ∈ assignments p g w.named prov, a.name = workerName w.named n ∧ a.instance_ = concrete n := by
  have member : concrete (workerName w.named n) ∈ Instances.translated w.named roots := List.mem_map.mpr ⟨n,m,rfl⟩
  obtain ⟨q,hq,eq⟩ := (h.inventory.workers.members _).mpr ⟨_,.root member,rfl⟩
  change q.decl.name = workerName w.named n at eq
  obtain ⟨src,_,hit⟩ := h.resolve hq (eq.symm ▸ h.entry m)
  exact ⟨_,hit,eq,rfl⟩

theorem concrete_name (ma : a ∈ assignments p g w.named prov) (inst : a.instance_ = concrete n) :
    w.root n = a.symbol := by
  have named := h.table.root ma (by rw [inst]; rfl) (fun _ mb eq => h.coherent ma mb eq)
  rw [inst] at named
  change w.index.concrete[n]? = some a.symbol at named
  rw [Workers.root,Std.HashMap.getElem!_eq_get!_getElem?,named]
  rfl

/-- Each concrete export has a materialized or imported target, with the
    symbol derived from its defining source and no type parameters. -/
theorem root (m : n ∈ roots) :
    ∃ source body, p.findProc? n = some source ∧
      w.root n = workerSymbol p.records source (concrete n) ∧
      w.root n = w.index.change (workerName w.named n) ∧ w.byName[w.root n]? = some body := by
  obtain ⟨a,ma,local_,inst⟩ := h.localRoot m
  have bound := h.concrete_name ma inst
  obtain ⟨source,find,ident⟩ := (h.origin ma).identity
  rw [inst] at find ident
  obtain ⟨worker,found⟩ := Option.isSome_iff_exists.mp (h.present ma)
  rw [bound,←local_]
  exact ⟨source,worker,find,ident,(h.change ma).symm,found⟩

theorem available : n ∈ w.index.concrete ↔ ∃ a ∈ assignments p g w.named prov, a.instance_ = concrete n := by
  rw [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,h.table.roots]
  have condition (a : Assignment) : WorkerTable.concrete n a ↔ a.instance_ = concrete n := by
    unfold WorkerTable.concrete concrete
    cases a.instance_ <;> simp [and_comm]
  simp [WorkerTable.pick,condition]

theorem available_root (m : n ∈ roots) : n ∈ w.index.concrete := by
  obtain ⟨a,ma,_,eq⟩ := h.localRoot m
  exact h.available.mpr ⟨a,ma,eq⟩

theorem binding_origin (m : n ∈ w.index.concrete) :
    Instances.Needed p (roots.map concrete) (concrete n) ∧ ∃ source body, p.findProc? n = some source ∧
      w.root n = workerSymbol p.records source (concrete n) ∧ w.byName[w.root n]? = some body := by
  obtain ⟨a,ma,inst⟩ := h.available.mp m
  obtain ⟨source,get_,name⟩ := (h.origin ma).identity
  rw [inst] at get_ name
  have needed := (h.origin ma).instance_
  rw [inst] at needed
  obtain ⟨body,found⟩ := Option.isSome_iff_exists.mp (h.present ma)
  rw [h.concrete_name ma inst]
  exact ⟨needed,source,body,get_,name,found⟩

/-- Rebuilding dependencies of a link requires exactly the declarations
    visited by source instance selection, ignoring type multiplicity. -/
theorem reads_iff : n ∈ w.reads ↔ ∃ i, Instances.Needed p (roots.map concrete) i ∧ i.name = n := by
  simp only [←h.inventory.needed]
  unfold Workers.reads
  by_cases eq : w.named = []
  · simp only [eq,List.isEmpty_nil,↓reduceIte]
    have names : n ∈ w.index.names.toList.map Prod.fst ↔ n ∈ w.index.names := by simp
    rw [names,h.table.name]
    constructor
    · rintro ⟨a,ma,name⟩
      obtain ⟨q,m,origin,_⟩ := (h.origin ma).selected
      exact ⟨concrete q.decl.name,List.mem_map.mpr ⟨q,m,rfl⟩,origin.trans name⟩
    · rintro ⟨i,hit,original⟩
      obtain ⟨q,m,rfl⟩ := List.mem_map.mp hit
      obtain ⟨_,_,row⟩ := h.resolve m (.inl ⟨eq,rfl⟩)
      exact ⟨_,row,original⟩
  · have nonempty : w.named.isEmpty = false := by simpa using eq
    simp [Instances.inventory,nonempty,←List.mem_map,Function.comp_def,Std.HashSet.mem_iff_contains]

/-- The ABI is calculated over the selected source bodies with their
    installed call names. Rebuilding SSA preserves exactly these edges. -/
theorem flags : ((environment w.graph).getD n 0).testBit bit ↔ Rebase.Flag w.index.change g n bit := by
  rw [Environment.environment_iff,h.renamed,Rebase.flag_iff]

theorem grants_exact :
    ∃ table, originGrants w.graph = .ok table ∧ ∀ n grant,
      (grant ∈ table.getD n [] ↔ Rebase.Grant w.index.change g n grant) ∧
      (grant ∈ table.getD n [] → grant ∈ trusted) := by
  obtain ⟨table,found,allowed⟩ := Grants.authorized h.grants
  refine ⟨table,found,fun n grant => ⟨?_,fun m => allowed n m⟩⟩
  rw [Grants.originGrants_iff found,h.renamed,Rebase.grant_iff]

end Basis
end ViveProofs.Packages.NativeWorkers
