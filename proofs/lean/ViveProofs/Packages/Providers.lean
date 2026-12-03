-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Inventory
import ViveProofs.Packages.Symbols
import Vive.Compiler.Package.ABI

/-! Concrete native identities incorporate the implementations selected
    by the instance and its callees, including forwarded generic calls. -/
namespace ViveProofs.Packages.Providers
open Vive.Core Vive.Compiler.Package Instances

abbrev Named := List (ProcInstance × String)

def Target (p : Checked) (named : Named) (request : ProcInstance) (callee : String) :=
  ∃ selected, p.selectMethod request = .ok selected ∧ (selected,callee) ∈ named

def Binding (p : Checked) (request : ProcInstance) (symbol : String) :=
  ∃ selected q, p.selectMethod request = .ok selected ∧ p.findProc? selected.name = some q ∧
    selected ≠ request ∧ workerSymbol p.records q selected = symbol

def sources (p : Checked) (named : Named) : Symbols (ProcInstance × String) where
  name := Prod.snd
  calls pair n := ∃ request, Requested p pair.1 request ∧ Target p named request n
  offers pair n := ∃ request, Requested p pair.1 request ∧ Binding p request n

def Requires (p : Checked) (named : Named) (worker symbol : String) :=
  (sources p named).Requires named worker symbol

structure Indexed (p : Checked) (named : Named) : Prop where
  distinct : (named.map Prod.fst).Nodup
  covers : Covers p [] (named.map Prod.fst)

theorem indexed (h : p.specializeRoots roots = .ok (graph,named)) : Indexed p named := by
  have iv := Instances.native h
  cases named with
  | nil => exact ⟨by simp,by constructor <;> simp⟩
  | cons a as => exact ⟨iv.distinct, ⟨by simp,iv.resolved.resolved,iv.resolved.closed⟩⟩

variable {p : Checked} {named : Named}

private theorem lookup (h : Indexed p named) (m : (i,n) ∈ named) : (Std.HashMap.ofList named)[i]! = n := by
  have got : (Std.HashMap.ofList named)[i]? = some n :=
    Std.HashMap.getElem?_ofList_of_mem (by simp) (by simpa [List.Nodup,List.pairwise_map] using h.distinct) m
  simp [Std.HashMap.getElem!_eq_get!_getElem?,got]

private theorem worker (h : p.findProc? n = some q) : p.proceduresByName[n]! = q := by
  rw [Std.HashMap.getElem!_eq_get!_getElem?,Typing.Contracts.indexed,h]; rfl

private abbrev Lists := List String × List String

private def add (p : Checked) (named : Named) (row : Lists) (req : ProcInstance) : Result Lists := do
  let dst ← p.selectMethod req
  let owner := if req == dst then row.2 else workerSymbol p.records p.proceduresByName[dst.name]! dst :: row.2
  return ((Std.HashMap.ofList named)[dst]! :: row.1, owner)

/-- A request must resolve to an instance already present in the symbol index. -/
private def Available (p : Checked) (named : Named) (req : ProcInstance) :=
  ∃ j, p.selectMethod req = .ok j ∧ j ∈ named.map Prod.fst

private theorem contribution (h : Indexed p named) (ready : Available p named req) (start : Lists) :
    ∃ after, add p named start req = .ok after ∧
      (∀ n, n ∈ after.1 ↔ Target p named req n ∨ n ∈ start.1) ∧
      (∀ n, n ∈ after.2 ↔ Binding p req n ∨ n ∈ start.2) := by
  obtain ⟨j,sel,mem⟩ := ready
  obtain ⟨⟨s,t⟩,origin,eq⟩ := List.mem_map.mp mem
  change s = j at eq
  subst s
  obtain ⟨q,read,_⟩ := (h.covers.resolved _ mem).1
  have target (n) : Target p named req n ↔ n = t := by
    simp only [Target,sel,Except.ok.injEq,exists_eq_left']
    exact ⟨fun m => (lookup h m).symm.trans (lookup h origin),fun eq => eq ▸ origin⟩
  simp only [add,sel,bind,Except.bind,pure,Except.pure,lookup h origin,worker read]
  refine ⟨_,rfl,fun n => by simp [target],fun n => ?_⟩
  simp only [Binding,sel,Except.ok.injEq,exists_and_left,exists_eq_left',read,Option.some.injEq]
  by_cases same : req = j
  · simp [same]
  · simp [same,Ne.symm same,eq_comm (a := n)]

private theorem collect (h : Indexed p named) (xs : List ProcInstance) (start : Lists)
    (ready : ∀ i ∈ xs, Available p named i) :
    ∃ after, xs.foldlM (add p named) start = .ok after ∧
      (∀ n, n ∈ after.1 ↔ (∃ i ∈ xs, Target p named i n) ∨ n ∈ start.1) ∧
      (∀ n, n ∈ after.2 ↔ (∃ i ∈ xs, Binding p i n) ∨ n ∈ start.2) := by
  induction xs generalizing start with
  | nil => exact ⟨start,rfl,by simp,by simp⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ready
    obtain ⟨mid,step,callee,provider⟩ := contribution h ready.1 start
    obtain ⟨out,rest,child,more⟩ := ih mid ready.2
    exact ⟨out,by simp [List.foldlM_cons,step,rest,bind,Except.bind],
      fun n => by simp [child,callee,or_assoc,or_left_comm],
      fun n => by simp [more,provider,or_assoc,or_left_comm]⟩

private theorem site (h : Indexed p named) (m : w ∈ named) :
    ∃ r, providerSite p p.proceduresByName (Std.HashMap.ofList named) w = .ok r ∧ (sources p named).Describes w r := by
  obtain ⟨i,n⟩ := w
  have mem : i ∈ named.map Prod.fst := List.mem_map.mpr ⟨(i,n),m,rfl⟩
  have q := h.covers.resolved i mem
  obtain ⟨proc,xs,found,read,requests⟩ := q.sites
  have ok (req) (asked : req ∈ xs) : Available p named req := by
    have request := (requests _).mp asked
    obtain ⟨j,chosen⟩ := q.2 req request
    exact ⟨j,chosen,h.covers.closed i mem j ⟨req,request,chosen⟩⟩
  obtain ⟨⟨children,own⟩,done,edges,labels⟩ := collect h xs ([],[]) ok
  refine ⟨⟨n,children,own.eraseDups⟩,?_,rfl,?_,?_⟩
  · simp only [providerSite,worker found,read,bind,Except.bind]
    change (xs.foldlM (add p named) ([],[])).bind _ = _
    rw [done]; rfl
  · simpa [sources,requests] using edges
  · simpa [sources,requests,mem_eraseDups] using labels

private theorem no_binding (empty : p.methods = []) : ¬ Requires p named n k := by
  intro hit
  obtain ⟨_,_,req,_,j,_,done,_,diff,_⟩ := Symbols.Requires.origin hit
  simp [Checked.selectMethod,MethodTable.select,empty,Checked.checkMethodBounds,
    bind,Except.bind,pure,Except.pure] at done
  exact diff done.symm

/-- The concrete index suffices to resolve every transitive selection.
    Each provider changes a request into the implementation at a named
    symbol. Ordinary direct calls carry their callees' existing bindings. -/
theorem selected (h : Indexed p named) :
    ∃ table, selectedProviders p named = .ok table ∧
      ∀ n k, k ∈ table.getD n [] ↔ Requires p named n k := by
  unfold selectedProviders
  cases empty : p.methods.isEmpty
  · have get : ∃ table, Dependencies.names.analyzeM named (providerSite p p.proceduresByName (Std.HashMap.ofList named)) = .ok table :=
      (Dependencies.analyzeM_ok _).mpr fun _ m => let ⟨r,ok,_⟩ := site h m; ⟨r,ok⟩
    obtain ⟨table,done⟩ := get
    refine ⟨table,done,fun _ _ => Symbols.analyze ?_ done⟩
    intro _ m r hit
    obtain ⟨a,ok,described⟩ := site h m
    cases Except.ok.inj (ok.symm.trans hit)
    exact described
  · exact ⟨{},rfl,fun n k => by simp [no_binding (List.isEmpty_iff.mp empty)]⟩

/-- Applies directly after the native planner's multi-root specialization. -/
theorem native (ran : p.specializeRoots roots = .ok (graph,named)) :
    ∃ table, selectedProviders p named = .ok table ∧
      ∀ n k, k ∈ table.getD n [] ↔ Requires p named n k :=
  selected (indexed ran)

end ViveProofs.Packages.Providers
