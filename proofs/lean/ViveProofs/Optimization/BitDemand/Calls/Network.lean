-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Component
import ViveProofs.Optimization.BitDemand.Calls.Edges
import ViveProofs.Optimization.WordFacts.Feedback.Lookup

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

open WordFacts.Feedback (Unique candidate)
open Vive.Core.BitDemand (candidates hasWide)

abbrev selected (g : Checked) (root : String) := network g root (g.procs.filter hasWide)
abbrev proc (net : Network g) (n : String) := net.workers.get! n

private theorem eligible (hit : (candidates g).contains n) :
    ∃ p ∈ g.procs, p.decl.name = n ∧ p.decl.nativeLeaf.isNone := by
  rw [candidates,Std.HashMap.contains_ofList,List.contains_iff_mem] at hit
  obtain ⟨pair,in_,eq⟩ := List.mem_map.mp hit
  obtain ⟨p,member_,pick⟩ := List.mem_filterMap.mp in_
  split at pick
  · cases Option.some.inj pick
    exact ⟨p,member_,eq,by assumption⟩
  · contradiction

theorem included (q : CheckedProc) (mem : q ∈ g.procs) (live : q.decl.nativeLeaf.isNone) :
    (candidates g).contains q.decl.name := by
  rw [candidates,Std.HashMap.contains_ofList,List.contains_iff_mem]
  apply List.mem_map.mpr
  exact ⟨(q.decl.name,q),List.mem_filterMap.mpr ⟨q,mem,by simp [live]⟩,rfl⟩

theorem worker (names : Unique g) (hit : (candidates g).contains n) :
    let p := (candidates g).get! n
    p ∈ g.procs ∧ p.decl.name = n ∧ p.decl.nativeLeaf.isNone := by
  obtain ⟨q,mem,rfl,live⟩ := eligible hit
  rw [candidate names mem live]
  exact ⟨mem,rfl,live⟩

private theorem Direct.peers (h : Direct ws a b ins) : ws.contains a ∧ ws.contains b := by
  unfold Direct at h
  split at h
  · obtain ⟨rfl,src,dst,_⟩ := h
    exact ⟨src,dst⟩
  · contradiction

private theorem reachable (h : v ∈ next (edges g ws root) u) : ws.contains v := by
  rcases List.mem_append.mp h with left|right
  · rcases (records g ws root (.caller v u)).mp left with no|⟨_,_,_,_,rfl,d⟩
    · contradiction
    · exact d.peers.1
  · rcases (records g ws root (.callee u v)).mp right with no|⟨_,_,_,_,_,d⟩
    · contradiction
    · exact d.peers.2

theorem active (h : n ∈ (selected g root).active) : (candidates g).contains n := by
  rcases (active_iff ..).mp h with start | path
  · obtain ⟨q,_,with_⟩ := List.mem_filterMap.mp start
    split at with_
    · cases Option.some.inj with_; assumption
    · contradiction
  · exact reachable (by assumption)

def Client (q : CheckedProc) (target : String) :=
  ∃ site ∈ q.graph.sites, ∃ args i j, site.instruction = .step (.call target [] args []) i j

private theorem Client.raw (h : Client q target) : ∃ args i j, (.step (.call target [] args []) i j : Instr) ∈ q.code := by
  obtain ⟨site,mem,args,i,j,call⟩ := h
  have in_ : site.lower ∈ q.code := by
    rw [CheckedProc.code,q.graph.frame_eq]
    exact Array.mem_map.mpr ⟨site,mem,rfl⟩
  rw [SSA.Site.lower,call] at in_
  exact ⟨_,i,j,in_⟩

structure Connected (net : Network g) : Prop where
  neighbors : ∀ n ∈ net.active, ∀ u ∈ next net.graph n, u ∈ net.active
  callers : ∀ a ∈ net.active, ∀ b ∈ net.active, Client (proc net a) b → a ∈ net.graph.callers.getD b []

theorem connected_graph (names : Unique g) : Connected (selected g root) := by
  refine ⟨fun _ p _ q => (active_iff ..).mpr (.follow ((active_iff ..).mp p) q),?_⟩
  intro a src b dst call
  let q := proc (selected g root) a
  obtain ⟨mem,eq,live⟩ := worker names (active src)
  obtain ⟨args,i,j,at_⟩ := call.raw
  apply (records g (candidates g) root (.caller a b)).mpr
  refine .inr ⟨q,mem,_,at_,eq,?_⟩
  change q.decl.name = a at eq
  exact ⟨rfl,eq.symm ▸ active src,active dst,rfl,rfl⟩

theorem usedWide (mem : q ∈ g.procs) (wide : hasWide q) (live : q.decl.nativeLeaf.isNone) :
    q.decl.name ∈ (selected g root).wide ∧ q.decl.name ∈ (selected g root).active := by
  have h := List.mem_filter.mpr ⟨mem,wide⟩
  constructor
  · apply (member _).mpr
    exact List.mem_map_of_mem h
  · apply (active_iff ..).mpr
    refine .start (List.mem_filterMap.mpr ⟨q,h,?_⟩)
    change (if (candidates g).contains q.decl.name then _ else _) = _
    rw [included q mem live]
    rfl

theorem caller_active (q : CheckedProc) (mem : q ∈ g.procs) (live : q.decl.nativeLeaf.isNone)
    (edge : Client q k) (done : k ∈ (selected g root).active) : q.decl.name ∈ (selected g root).active := by
  obtain ⟨args,i,j,hit⟩ := edge.raw
  have link : Known (selected g root).graph (.caller q.decl.name k) :=
    (records g (candidates g) root _).mpr (.inr ⟨q,mem,_,hit,rfl,rfl,included q mem live,active done,rfl,rfl⟩)
  exact (active_iff ..).mpr (.follow ((active_iff ..).mp done) (List.mem_append_left _ link))

theorem receives (root : String) : Known (selected g root).graph (.external root) :=
  (records _ _ _ _).mpr (.inl (.inl rfl))

end ViveProofs.Optimization.BitDemand.Calls
