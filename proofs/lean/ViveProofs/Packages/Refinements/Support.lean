-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Refinements.Provenance
import ViveProofs.Optimization.WordFacts.Physical.Backward

namespace ViveProofs.Packages.Refinements
open Vive.Core Vive.Compiler.Package

open Reference Optimization.WordFacts.Physical
open Refinement (Contracts)

def requests (q : CheckedProc) (rules : Contracts) (plan : CallFrame.Plan) : Backward Obligation where
  pc := Obligation.pc
  describe := reprStr
  initial := Starts q rules
  edge := fun pc => Supports rules plan pc (here (context q) pc)
  base := fromEntry q rules
  prior := fun pc => prior rules plan pc (here (context q) pc)
  weaken := Supports.weaken

structure Support (q : CheckedProc) (rules : Contracts) (plan : CallFrame.Plan) where
  path : Paths (context q)
  rules_ : (requests q rules plan).Closed path (path.live.flatMap (requirements q rules))

def support (q : CheckedProc) (rules : Contracts) (plan : CallFrame.Plan) (path : Paths (context q)) :
    Except String (Support q rules plan) := do
  let deps ← (requests q rules plan).close path (path.live.flatMap (requirements q rules))
  return ⟨path,deps⟩

def Covered (q : CheckedProc) (rules : Contracts) (plan : CallFrame.Plan) (pc : Nat) (s : Slots) :=
  ∃ t : Support q rules plan, pc ∈ t.path.live ∧ NeedAt pc s t.rules_.needs

theorem Support.before (t : Support q rules plan) (entry : Domain rules q.decl.name "entry" s) :
    Covered q rules plan 0 s :=
  ⟨t,t.path.first,fun d mem pc => (t.rules_.from_ d mem).initial pc s entry⟩

theorem Covered.step (prior_ : Covered q rules plan pc s) (move : Movement rules plan q pc s dst next) :
    Covered q rules plan dst next := by
  obtain ⟨t,live,old⟩ := prior_
  obtain ⟨site,exit,hit,arc,tx,recv⟩ := move
  have edge : (dst,exit) ∈ arcs (context q) pc := by
    change (dst,exit) ∈ (q.graph.sites[pc]?).elim [] _
    simpa only [hit,Option.elim_some] using arc
  rw [←located (c := context q) hit] at tx recv
  refine ⟨t,t.path.closed _ live _ edge,fun d mem same => ?_⟩
  subst dst
  exact (t.rules_.from_ d mem).edge _ live exit edge _ _ old tx recv

theorem Covered.sources (h : Covered q rules plan pc s) : Sources q rules pc s := by
  obtain ⟨t,live,all⟩ := h
  intro slot r x src got
  exact all _ (t.rules_.contains _ (List.mem_flatMap.mpr ⟨pc,live,required src⟩)) rfl x got

end ViveProofs.Packages.Refinements
