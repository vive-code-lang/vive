-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Reselection.Plan

/-! In a mixed host and archive link, host capability checks follow the
    source closure of just the hosts present in the selected graph.
    A requested host must have an installed concrete source binding. -/
namespace ViveProofs.Packages.Reselection
open Vive.Core Vive.Compiler.Package
open Instances (concrete Needed)
open Layout (ProtocolFree)
open NativeWorkers (Basis)

private theorem operation (f : String → String) (r : ReadMap) (ins : Instr) :
    Layout.protocol (r.instruction (renameCall f ins)) = Layout.protocol ins := by
  cases ins <;> try rfl
  rename_i op _ _
  cases op <;> try rfl
  case destination op | object op | host op | protocol op | bank op => cases op <;> rfl

private theorem protocol (idx : WorkerIndex) (g : Checked) (q : CheckedProc) :
    ProtocolFree (Rebase.body idx g q) ↔ ProtocolFree q := by
  let next := Rebase.body idx g q
  have same : next.code.map Layout.protocol = q.code.map Layout.protocol :=
    Rebase.gather _ _ _ Layout.protocol (operation _)
  have any_ : next.code.any Layout.protocol = q.code.any Layout.protocol := by
    have found := congrArg (fun xs : Array Bool => xs.toList.any id) same
    simpa [←Array.any_toList] using found
  rw [←Layout.free_iff,←Layout.free_iff,any_]
  rfl

def Callable (p : Checked) (ns : List String) :=
  ∀ q, Needed p (ns.map concrete) (concrete q.decl.name) → p.procedure q.decl.name = .ok q → ProtocolFree q

def hosted (reads : List String) (es : List Export) :=
  (es.filter fun e => e.host && reads.contains e.name).map (·.name)

def active (roots reads : List String) (es : List Export) := if es.all (·.host) then roots else hosted reads es

variable (b : Basis p roots trust archive w g prov) (plain : w.named = []) (mono : Resolution.Concrete p)
include b plain

theorem indexed (m : q ∈ g.procs) : w.byName[w.root q.decl.name]! = Rebase.body w.index g q := by
  rw [Std.HashMap.getElem!_eq_get!_getElem?,b.lookup,Typing.Contracts.indexed,
    Instances.procedure_iff.mp (installed b plain m)]
  rfl

theorem available : n ∈ w.index.concrete ↔ n ∈ w.reads := by
  rw [reads_iff b plain]
  constructor
  · exact fun m => (b.binding_origin m).1
  · intro live
    obtain ⟨_,q,m,_,key⟩ := known (selected b plain) live
    change q.decl.name = n at key
    obtain ⟨_,_,found⟩ := b.resolve m (.inl ⟨plain,rfl⟩)
    exact b.available.mpr ⟨_,found,congrArg concrete key⟩

theorem sources (exports : List Export) :
    w.presentHosts exports = (hosted w.reads exports).map (concrete ∘ w.root) := by
  induction exports with
  | nil => rfl
  | cons e es ih =>
    unfold Workers.presentHosts hosted at *
    simp only [List.filterMap_cons,List.filter_cons]
    by_cases live : e.host
    case neg => simp [live,ih]
    cases hit : w.index.concrete[e.name]? with
    | none =>
      have no : e.name ∉ w.reads := by
        rw [←available b plain,Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,hit]
        simp
      simp [no,live,ih]
    | some name =>
      have yes : e.name ∈ w.reads := by
        rw [←available b plain,Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,hit]; rfl
      have root : w.root e.name = name := by rw [Workers.root,Std.HashMap.getElem!_eq_get!_getElem?,hit]; rfl
      simp [live,yes,root,ih,concrete]

theorem full : Capabilities.checkCallable w.graph = .ok () ↔ Callable p roots := by
  rw [Layout.callable_iff,b.renamed,Rebase.bodies]
  simp only [List.forall_mem_map,protocol,original (selected b plain),and_imp,Callable]

omit b plain in
private def part (w : Workers) (seeds : List ProcInstance) : Result _root_.Unit := do
  let seen ← w.graph.instancesFrom seeds
  Capabilities.checkCallable {w.graph with procs := seen.map fun i => w.byName[i.name]!}

include mono in
private theorem from_hosts (sub : ns ⊆ w.reads) :
    part w (ns.map (concrete ∘ w.root)) = .ok () ↔ Callable p ns := by
  obtain ⟨k,keep,_,within⟩ := project (selected b plain) (fun _ hit => (reads_iff b plain).mp (sub hit))
  obtain ⟨order,ran,mapped⟩ := traversal b plain mono sub
  have key : order = Instances.inventory k [] := Except.ok.inj (ran.symm.trans (Instances.specialized keep))
  have body : (order.map (issued w)).map (fun i => w.byName[i.name]!) = k.procs.map (Rebase.body w.index g) := by
    rw [key]
    simp only [Instances.inventory,List.isEmpty_nil,↓reduceIte,List.map_map]
    exact List.map_congr_left fun _ m => indexed b plain (within m)
  simp only [part,mapped,bind,Except.bind,body,Layout.callable_iff,List.forall_mem_map,protocol,original keep,and_imp,Callable]

omit b plain in
private theorem empty : Callable p [] := by
  have absent {i} (need : Needed p [] i) : False := by
    induction need with
    | root h => cases h
    | call _ _ ih => exact ih
  exact fun _ h _ => (absent h).elim

omit b plain in
private theorem none_hosted {es : List Export} (no : ¬es.any (·.host)) : hosted reads es = [] := by
  simp only [hosted,List.map_eq_nil_iff,List.filter_eq_nil_iff]
  intro e m
  have n := List.any_eq_false.mp (Bool.eq_false_iff.mpr no) _ m
  simp [n]

include mono in
theorem host_policy (es : List Export) (mask : Option (Std.HashSet String)) :
    w.checkHosts es mask = .ok () ↔ w.missingHost es mask = none ∧ Callable p (active roots w.reads es) := by
  rw [Layout.checkHosts_iff]
  apply and_congr_right
  intro _
  have none_ : w.missingHost es none = none := rfl
  simp only [Workers.checkHosts,none_,pure_bind,active]
  by_cases all : es.all (·.host)
  · simp only [all,if_true]
    exact full b plain
  by_cases any_ : es.any (·.host)
  · simp only [all,any_,Bool.false_eq_true,if_false,if_true]
    have sub : hosted w.reads es ⊆ w.reads := by
      intro _ h
      obtain ⟨e,inside,rfl⟩ := List.mem_map.mp h
      have k := (List.mem_filter.mp inside).2
      simp only [Bool.and_eq_true,List.contains_iff_mem] at k
      exact k.2
    rw [sources b plain]
    exact from_hosts b plain mono sub
  simp [all,any_,none_hosted any_,pure,Except.pure,empty]

def Visible (p : Checked) (es : List Export) (s : Option Selection) :=
  ∀ e, Plans.Selected es s e → Needed p ((rootsFor s es).map concrete) (concrete e.name)

omit b plain in
theorem host_admission (b : Basis p (rootsFor sel es) trust archive w g prov) (plain : w.named = [])
    (mono : Resolution.Concrete p) :
    w.checkHosts es (Selection.mask sel) = .ok () ↔ Visible p es sel ∧ Callable p (active (rootsFor sel es) w.reads es) := by
  rw [host_policy b plain mono]
  refine and_congr ?_ Iff.rfl
  cases sel with
  | none =>
    refine ⟨fun _ e picked => .root ?_,fun _ => rfl⟩
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨e,picked.1,rfl⟩,rfl⟩
  | some s =>
    change w.missingHost es (some (.ofList s.selected)) = none ↔ _
    rw [Layout.coverage]
    simp only [available b plain,reads_iff b plain,Plans.Selected,Layout.Requested,Visible,Std.HashSet.contains_ofList,List.contains_iff_mem,and_imp]

omit b plain in
def Owner (q : CheckedProc) := q.decl.args.head?.any (·.ty == .owner)

omit b plain in
theorem public_host (cert : Plans.Certificate p es trust opts objs archive closed sel out l ws hs)
    (plain : out.specialized = false) (mono : Resolution.Concrete p)
    (m : r ∈ out.units) (host : r.host) :
    ∃ e key q, Plans.Selected es sel e ∧ (r.root,r.symbol) = (key,e.symbol) ∧ Binding p out key e.name q ∧
        (r.runtime ↔ Runtime p out (hostOnly closed es archive) e.name key ∨ Owner q) := by
  obtain ⟨e,picked,runs,_,_,spec⟩ := cert.external m host
  obtain ⟨_,_,proof⟩ := cert.layout.sources
  have simple : l.workers.named = [] := by simpa [cert.units.specialized] using plain
  have present := (cert.host_binding picked).1
  have mem : e.name ∈ l.workers.reads := cert.units.sources ▸ present
  obtain ⟨_,q,hq,find,name⟩ := known (selected proof simple) ((reads_iff proof simple).mp mem)
  change q.decl.name = e.name at name
  have assign := (assignment proof simple hq).1
  rw [name] at assign
  have owner_ : HostRecipe.owner l e = Owner q := by
    have stored := indexed proof simple hq
    rw [name] at stored
    unfold HostRecipe.owner HostRecipe.procedure HostRecipe.root Workers.exportRoot
    rw [stored]; rfl
  refine ⟨e,l.workers.root e.name,q,picked,by rw [spec.entry,spec.symbol]; rfl,⟨present,find,assign⟩,?_⟩
  simp only [runs,Plans.Runtime,HostRecipe.root,Workers.exportRoot,owner_,Runtime,Banked,feature proof simple mono mem]

omit b plain in
/-- A source-built host recipe records the canonical source binding.
    Its runtime is required by the owner's storage, by reachable
    protocol operations, or by a bank that can be live on entry. -/
theorem deployed {req : LinkRequest} (base : Resolution.Grounded inputs units)
    (ran : req.compile units = .ok out) (plain : out.specialized = false) :
    ∃ p, link units = .ok p ∧ Visible p req.exports req.selection ∧
      Callable p (active (rootsFor req.selection req.exports) out.reads req.exports) ∧
      ∀ r ∈ out.units, r.host → ∃ e key q, Plans.Selected req.exports req.selection e ∧
        (r.root,r.symbol) = (key,e.symbol) ∧ Binding p out key e.name q ∧
        (r.runtime ↔ Runtime p out (hostOnly req.closed req.exports (.ofList req.archiveWorkers)) e.name key ∨ Owner q) := by
  obtain ⟨p,l,_,_,linked,cert⟩ := Plans.compiled ran
  have normal := base.concrete linked
  obtain ⟨_,_,proof⟩ := cert.layout.sources
  have empty : l.workers.named = [] := by simpa [cert.units.specialized] using plain
  obtain ⟨good,safe⟩ := (host_admission proof empty normal).mp cert.layout.hosts
  exact ⟨p,linked,good,by rw [cert.units.sources]; exact safe,fun _ => public_host cert plain normal⟩

end ViveProofs.Packages.Reselection
