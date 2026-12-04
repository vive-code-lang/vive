-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Reselection.Hosts
import ViveProofs.Packages.Rebase.Body

/-! Reselecting a checked source worker preserves its packed native
    body, including resolved source operands, allocated instructions,
    frame occupancy and fault cleanup. -/
namespace ViveProofs.Packages.Reselection
open Vive.Core Vive.Compiler.Package
open NativeWorkers (Basis)
open Instances (concrete Needed)

theorem signature_of_list (ds : List Proc) (name : String) (entry : Array SSA.Formal)
    (m : ∃ d ∈ ds, d.name = name) (all : ∀ d ∈ ds, d.name = name → SSA.signature d = entry) :
    (SSA.signatures ds)[name]? = some entry := by
  induction ds using fromLast with
  | nil => simp at m
  | append_singleton xs d ih =>
    have append : SSA.signatures (xs ++ [d]) = (SSA.signatures xs).insert d.name (SSA.signature d) := by
      simp [SSA.signatures]
    rw [append,Std.HashMap.getElem?_insert]
    by_cases hit : d.name = name
    · simp [hit,all d (by simp) hit]
    have found : ∃ d ∈ xs, d.name = name := by
      obtain ⟨s,mem,eq⟩ := m
      rcases List.mem_append.mp mem with l | r
      · exact ⟨s,l,eq⟩
      cases List.mem_singleton.mp r
      contradiction
    simpa [hit] using ih found (fun v m => all v (List.mem_append_left _ m))

theorem signature_iff {idx : WorkerIndex} (one : Exclusive g idx.change) (m : r ∈ g.procs) :
    (idx.signatures g).get! (idx.change r.decl.name) = SSA.signature r.decl := by
  let named := g.procs.map fun q => {q.decl with name := idx.change q.decl.name}
  have hit : (SSA.signatures named)[idx.change r.decl.name]? = some (SSA.signature r.decl) := by
    refine signature_of_list _ _ _ ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,rfl⟩ ?_
    intro d mem use_
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mem
    cases one x mx r m use_
    rfl
  change (SSA.signatures named)[idx.change r.decl.name]! = _
  rw [Std.HashMap.getElem!_eq_get!_getElem?,hit]
  rfl

private theorem invoked {q : CheckedProc} {pc : Nat} (all : q.allReachable = .ok true)
    (site : q.code[pc]? = some (.step (.call n ts args windows) yes no)) : q.Invokes n ts := by
  rcases (CheckedProc.allReachable_iff _).mp all with ⟨local_,whole⟩ | ⟨_,empty⟩
  · exact .inl ⟨local_,pc,_,_,_,_,(whole pc).mpr (Array.getElem?_eq_some_iff.mp site).1,site⟩
  · simp [Array.isEmpty_iff.mp empty] at site

variable (old : Basis p roots trust archive w g providerSet) (op : w.named = [])
    (new : Basis p more allowed saved v h providerSet₂) (np : v.named = [])
    (same : Resolution.Concrete p)
include old op new np

private theorem agreeing (x : q ∈ g.procs) (y : q ∈ h.procs) :
    w.index.change q.decl.name = v.index.change q.decl.name ∧
      (w.index.signatures g).get! (w.index.change q.decl.name) = (v.index.signatures h).get! (v.index.change q.decl.name) := by
  obtain ⟨a,b⟩ := assignment old op x
  obtain ⟨c,d⟩ := assignment new np y
  exact ⟨(b.trans a).trans (d.trans c).symm,(signature_iff (exclusive old op) x).trans (signature_iff (exclusive new np) y).symm⟩

include same in
private theorem shared (x : q ∈ g.procs) (y : q ∈ h.procs) (req : q.Invokes n ts) :
    ∃ target ∈ g.procs, target ∈ h.procs ∧ target.decl.name = n := by
  obtain ⟨live,found⟩ := (original (selected old op)).mp x
  obtain ⟨_,_,edge_⟩ := call (selected old op) same live found req
  have also := ((original (selected new np)).mp y).1
  obtain ⟨_,target,in_,find_,name⟩ := known (selected old op) (.call live edge_)
  exact ⟨target,in_,(original (selected new np)).mpr (by rw [name]; exact ⟨.call also edge_,find_⟩),name⟩

include same in
theorem packed (x : q ∈ g.procs) (y : q ∈ h.procs) :
    Body.pack w.byName[w.root q.decl.name]! = Body.pack v.byName[v.root q.decl.name]! := by
  have both {n ts} (call : q.Invokes n ts) : w.index.change n = v.index.change n ∧
      (w.index.signatures g).get! (w.index.change n) = (v.index.signatures h).get! (w.index.change n) := by
    obtain ⟨callee,a,b,rfl⟩ := shared old op new np same x y call
    obtain ⟨renamed,agreement⟩ := agreeing old op new np a b
    exact ⟨renamed,by rw [agreement,renamed]⟩
  obtain ⟨reusable,live⟩ := (KeyLower.sourceGraphWith_results (search (selected old op))).2.2.2 q x
  have empty : q.decl.byteMap = none := by
    simp only [KeyLower.reusableBody,Bool.and_eq_true,Option.isNone_iff_eq_none] at reusable
    exact reusable.1.1.2
  rw [indexed old op x,indexed new np y]
  exact Rebase.packed q _ _ _ _ ⟨(agreeing old op new np x y).1,
    fun _ _ _ _ _ _ _ site => (both (invoked live site)).1,fun driver _ _ hit => (both (.inr ⟨driver,hit⟩)).1,
    fun _ hit => by rw [empty] at hit; contradiction⟩
    (fun _ _ _ _ _ _ _ site => (both (invoked live site)).2)

end ViveProofs.Packages.Reselection
