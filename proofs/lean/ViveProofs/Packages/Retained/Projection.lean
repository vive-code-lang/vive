-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Restriction
import ViveProofs.Packages.Retained.Names

/-! Inputs are stable at shared symbols, even if the selected anchors
    differ in both directions. For an unnumbered graph the selector
    establishes that every physical instruction is reachable. -/
namespace ViveProofs.Packages.Retained
open Vive.Core Vive.Compiler.Package
open NativeWorkers (Basis)

theorem rebase (f : String → String) (sigs : SSA.Signatures) (q : CheckedProc) :
    (renameWorker f sigs q).allReachable = q.allReachable := by
  let r := renameWorker f sigs q
  unfold CheckedProc.allReachable
  by_cases loc : q.LocalBody
  · have e : r.LocalBody := loc
    rw [r.bodyFlow_local e,q.bodyFlow_local loc,Rebase.flow]
    cases ProcFlow.ofCode q.code <;> rfl
  · have e : ¬r.LocalBody := loc
    rw [r.bodyFlow_callback e,q.bodyFlow_callback loc]
    have m := Rebase.size f sigs q
    change Except.ok r.code.isEmpty = Except.ok q.code.isEmpty
    unfold Array.isEmpty
    rw [m]

theorem reachable (h : q.allReachable = .ok true) (call : Inputs.Calls q n) : n ∈ calls q := by
  obtain ⟨ts,args,ws,y,o,here⟩ := call
  obtain ⟨pc,hit⟩ := List.mem_iff_getElem?.mp here
  rw [Array.getElem?_toList] at hit
  have alive := (Array.getElem?_eq_some_iff.mp hit).1
  have invoked : q.Invokes n ts := by
    rcases q.allReachable_iff.mp h with ⟨local_,v⟩|⟨_,empty_⟩
    · exact .inl ⟨local_,pc,args,ws,y,o,(v pc).mpr alive,hit⟩
    · have zero : q.code.size = 0 := by simpa [Array.isEmpty] using empty_
      omega
  have sites : ∃ vs, q.callSites = .ok vs := by
    unfold CheckedProc.allReachable at h
    unfold CheckedProc.callSites
    cases e : q.bodyFlow
    · rw [e] at h; cases h
    · exact ⟨_,rfl⟩
  obtain ⟨xs,ran⟩ := sites
  rw [calls,ran]
  exact List.mem_map.mpr ⟨(n,ts),(CheckedProc.callSites_iff ran).mpr invoked,rfl⟩

private theorem key {w : Workers} (b : Basis p ns trust pub w g v) :
    k ∈ w.byName ↔ (w.graph.findProc? k).isSome := by
  rw [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,b.lookup,Typing.Contracts.indexed]

theorem entire (b : Basis p ns trust pub w g v) (plain : w.named = []) (r : w.graph.findProc? n = some q) :
    q.allReachable = .ok true := by
  obtain ⟨local_,mem,_,_,rfl⟩ := Reselection.origin b plain r
  rw [Rebase.body,rebase]
  exact ((KeyLower.sourceGraphWith_results (Reselection.search (Reselection.selected b plain))).2.2.2 local_ mem).2

theorem closed (b : Basis p ns trust pub w g v) (plain : w.named = []) (mono : Resolution.Concrete p) : Inputs.Closed w.graph := by
  intro n q read k call
  have yes := reachable (entire b plain read) call
  have eq : w.byName[n]! = q := by
    rw [Std.HashMap.getElem!_eq_get!_getElem?,b.lookup,Typing.Contracts.indexed,read]
    rfl
  have found := (key b).mpr (show (w.graph.findProc? n).isSome by rw [read]; rfl)
  exact (key b).mp (Reselection.closed b plain mono found (eq.symm ▸ yes))

theorem agreement (a : Basis p xs t u w g pv) (left : w.named = []) (b : Basis p ys ts us v h pr) (right : v.named = [])
    (mono : Resolution.Concrete p) : Inputs.Agreement w.graph v.graph := by
  refine ⟨worker_names a left,worker_names b right,closed a left mono,closed b right mono,?_⟩
  intro n x y m k
  rw [←Typing.Contracts.indexed,←a.lookup] at m
  rw [←Typing.Contracts.indexed,←b.lookup] at k
  have eq := Reselection.shared_body a left b right mono m k
  exact ⟨congrArg Body.decl eq,congrArg Body.code eq⟩

def positions (b : Boundary) := match b.body.decl.nativeLeaf with
  | some (.linked w) => some w.retained
  | _ => none

def installed (records : List Record) (q : CheckedProc) (mask : List Nat) :=
  if (suppliedLeaf records q.decl).isNone then some mask else match q.decl.nativeLeaf with
  | some (.linked w) => some w.retained
  | _ => none

theorem reads (h : Layout.Derived l p es trust sums obj pub mode sel) :
    positions (l.facts.read k) = installed l.workers.graph.records l.workers.byName[k]! ((InputPlan.analyze l.workers.graph).getD k []) := by
  obtain ⟨_,_,get⟩ := h.facts
  cases e : suppliedLeaf l.workers.graph.records l.workers.byName[k]!.decl
  · obtain ⟨abi,typed,body⟩ := (get k).defined e
    simp only [positions,body,installed,e]
    exact congrArg some typed.retained
  · rename_i v
    have fact := (get k).installed (by rw [e]; rfl)
    simp only [positions,fact,Body.pack,installed,e]
    rfl

theorem unchanged (a : Layout.Derived l p es t old obj pub mode sel) (left : l.workers.named = [])
    (b : Layout.Derived r p ns trust sums objs image standalone clip) (right : r.workers.named = [])
    (mono : Resolution.Concrete p) (common : Inputs.Shared l.workers.graph r.workers.graph n) :
    positions (l.facts.read n) = positions (r.facts.read n) := by
  obtain ⟨_,_,x⟩ := a.sources
  obtain ⟨_,_,y⟩ := b.sources
  have ok := agreement x left y right mono
  have masks := ok.analyze common
  obtain ⟨i,m⟩ := Option.isSome_iff_exists.mp common.1
  obtain ⟨j,k⟩ := Option.isSome_iff_exists.mp common.2
  rw [reads a,reads b,masks]
  have exact_ := ok.body _ _ _ m k
  simp only [Std.HashMap.getElem!_eq_get!_getElem?,x.lookup,y.lookup,Typing.Contracts.indexed,m,k,Option.get!_some]
  simp only [installed,exact_.1,(Reselection.schema x left).1,(Reselection.schema y right).1]

/-- Two compilations of the same source-built images with any two root,
    export and trust lists have the same ordered argument ABI wherever
    both retain the same monomorphic object symbol. -/
theorem emitted {old new : LinkRequest} (history : Resolution.Grounded inputs units)
    (prior : old.compile units = .ok before) (current : new.compile units = .ok after)
    (left : before.specialized = false) (right : after.specialized = false)
    (x : (n,m) ∈ before.facts) (y : (n,k) ∈ after.facts) : positions m = positions k := by
  obtain ⟨p,_,_,_,link_,a⟩ := Plans.compiled prior
  obtain ⟨v,_,_,_,read,b⟩ := Plans.compiled current
  cases Except.ok.inj (link_.symm.trans read)
  obtain ⟨u,rfl⟩ := a.fact.mp x
  obtain ⟨w,rfl⟩ := b.fact.mp y
  apply unchanged a.layout (by simpa [a.units.specialized] using left) b.layout
    (by simpa [b.units.specialized] using right) (history.concrete link_)
  exact ⟨Option.isSome_iff_exists.mpr (a.layout.installed (a.worker_request.mp u)),
    Option.isSome_iff_exists.mpr (b.layout.installed (b.worker_request.mp w))⟩

end ViveProofs.Packages.Retained
