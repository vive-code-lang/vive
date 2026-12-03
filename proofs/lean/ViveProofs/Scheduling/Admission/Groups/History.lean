-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Groups.Choices

namespace ViveProofs.Scheduling.Admission.Groups
open Vive.Core Reference

open Scheduler (Activation)
open Vive.Compiler.Correspondence.Tasks.History (Stamp)

def sites (q : CheckedProc) : List Point :=
  (List.range q.code.size).filterMap fun i =>
    if q.code[i]? matches some (.step .joinStart ..) then some (q.decl.name,i) else none

def locations (g : Checked) := g.procs.flatMap sites

def Saw (log : List Stamp) (a : Activation) (bit : Bool) :=
  ∃ e ∈ log, e.before = .active a ∧ gate a ∧ issued e.after = bit

theorem Saw.point (seen : Saw log a b) (here : a.frame.proc ∈ g.procs) : Groups.point a ∈ locations g := by
  obtain ⟨_,_,_,launch_,_⟩ := seen
  obtain ⟨_,_,hit⟩ := instruction launch_
  have pc := (Array.getElem?_eq_some_iff.mp hit).1
  exact List.mem_flatMap.mpr ⟨_,here,List.mem_filterMap.mpr ⟨_,List.mem_range.mpr pc,by simp [hit,Groups.point]⟩⟩

/-- On this history a physical location has one observed
    decision, regardless of which worker performs the visit. -/
structure Coherent (p : Checked) (log : List Stamp) : Prop where
  linked : ∀ {a b}, Saw log a b → a.frame.proc ∈ p.procs ∧ conditional a.frame.proc
  decisions : ∀ {a b c d}, Saw log a b → Saw log c d → point a = point c → b = d

def deniedSite (e : Stamp) : Option Point :=
  match e.before with
  | .active a => if gate a && !issued e.after then some (point a) else none
  | _ => none

def missed (log : List Stamp) := log.filterMap deniedSite

private theorem missed_iff : pt ∈ missed log ↔ ∃ a, Saw log a false ∧ point a = pt := by
  rw [missed,List.mem_filterMap]
  constructor
  · rintro ⟨s,h,ok⟩
    unfold deniedSite at ok
    split at ok <;> try contradiction
    rename_i a pre
    split at ok <;> try contradiction
    rename_i off
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at off
    exact ⟨a,⟨s,h,pre,off⟩,Option.some.inj ok⟩
  · rintro ⟨a,⟨s,h,pre,yes,off⟩,rfl⟩
    exact ⟨s,h,by simp [deniedSite,pre,yes,off]⟩

def covers (jobs : Jobs) (p : Checked) := ∀ pt ∈ locations p, pt ∈ positions jobs
instance : Decidable (covers jobs p) := by unfold covers; infer_instance

def chosen (jobs : Jobs) (log : List Stamp) := jobs.filter (fun j => (missed log).contains j.2)

private theorem selected_site : pt ∈ positions (chosen jobs log) ↔ pt ∈ positions jobs ∧ pt ∈ missed log := by
  unfold positions chosen
  rw [List.mem_map,List.mem_map]
  constructor
  · rintro ⟨j,h,rfl⟩
    obtain ⟨old,no⟩ := List.mem_filter.mp h
    exact ⟨⟨j,old,rfl⟩,by simpa using no⟩
  · rintro ⟨⟨j,h,rfl⟩,no⟩
    exact ⟨j,List.mem_filter.mpr ⟨h,by simpa using no⟩,rfl⟩

theorem deniedKey : key ∈ keys (chosen jobs log) ↔ ∃ a, (key,point a) ∈ jobs ∧ Saw log a false := by
  constructor
  · intro hit
    obtain ⟨⟨_,pt⟩,on,rfl⟩ := List.mem_map.mp hit
    obtain ⟨mem,no⟩ := List.mem_filter.mp on
    obtain ⟨a,seen,rfl⟩ := missed_iff.mp (show pt ∈ missed log by simpa using no)
    exact ⟨a,mem,seen⟩
  · rintro ⟨a,mem,seen⟩
    have hit : point a ∈ missed log := missed_iff.mpr ⟨a,seen,rfl⟩
    exact List.mem_map.mpr ⟨(key,point a),List.mem_filter.mpr ⟨mem,by simpa⟩,rfl⟩

theorem Coherent.vote (stable : Coherent p log) (all : covers jobs p) (hit : Saw log a b) :
    (!(mask (chosen jobs log)).rejects a.frame.proc a.frame.pc) = b := by
  obtain ⟨member,option_⟩ := stable.linked hit
  have present := all _ (hit.point member)
  have h : (mask (chosen jobs log)).rejects a.frame.proc a.frame.pc ↔ b = false := by
    simp only [rejects,selected_site,present,option_,true_and,and_true,missed_iff]
    exact ⟨fun ⟨_,h,eq⟩ => stable.decisions hit h eq.symm, fun e => ⟨_,e ▸ hit,rfl⟩⟩
  cases b <;> simp_all

theorem Coherent.agrees (stable : Coherent p log) (all : covers jobs p)
    (actual : ∀ s ∈ log, Seen policy decideVote s) : (mask (chosen jobs log)).agrees policy log := by
  intro s mem
  unfold Mask.compatible
  split
  · rename_i a hit
    intro gate_
    rw [stable.vote all ⟨s,mem,hit,gate_,rfl⟩]
    cases pos : issued s.after
    · rfl
    · obtain ⟨_,choice_⟩ := actual s mem a hit gate_
      have yes := Order.possible (choice_.symm.trans pos)
      simp [yes]
  · trivial

end ViveProofs.Scheduling.Admission.Groups
