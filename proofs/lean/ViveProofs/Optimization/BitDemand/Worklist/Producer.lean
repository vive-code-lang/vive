-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Worklist.Report
import ViveProofs.Optimization.BitDemand.Worklist.Agreement
import ViveProofs.Optimization.WordFacts.Feedback.Lowering

namespace ViveProofs.Optimization.BitDemand.Worklist
open Vive.Core SSA
open SSA.WordFacts (Context Cache known wordFacts compare?)
open Vive.Core.BitDemand (Mask Demand propagate)

open Vive.Core.BitDemand (Plan Inputs Exits Formals Issued)
open SSA.WordFacts (contextOf)
open WordFacts.Feedback (Unique assumptions)
open Native (Lowering)

def Produced (c : Context) (plan : Plan) :=
  plan = {} ∨ ∃ ins exits, plan = proposed c ins exits

private theorem single (q : CheckedProc) (fs : Array (Option UInt64)) :
    Produced (contextOf q fs) (Vive.Core.BitDemand.analyze q fs) := by
  rw [analyze_eq]
  split
  · exact .inr ⟨_,_,rfl⟩
  · exact .inl rfl

variable {q : CheckedProc} {g : Checked} {fs : Formals}

theorem issued (h : Issued g fs name plan) (unq : Unique g) (mem : q ∈ g.procs)
    (eq : q.decl.name = name) (live : q.decl.nativeLeaf.isNone) :
    Produced (contextOf q (fs q.decl.name)) plan := by
  cases h with
  | fallback hit =>
    rw [←eq] at hit
    rw [WordFacts.Feedback.localPlan unq mem hit]
    exact single _ _
  | single found =>
    cases WordFacts.Feedback.identical unq mem found eq
    exact single _ _
  | observed _ ins exits wide =>
    rw [←eq,WordFacts.Feedback.candidate unq mem live,observation]
    cases wide
    · exact .inl rfl
    · exact .inr ⟨ins,exits,rfl⟩

theorem program (unq : Unique g) (mem : q ∈ g.procs) (ordinary : q.decl.nativeLeaf.isNone) :
    Produced (contextOf q (fs q.decl.name)) ((Vive.Core.BitDemand.program g root fs).getD q.decl.name {}) := by
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases h : (Vive.Core.BitDemand.program g root fs)[q.decl.name]? with
  | none => exact .inl rfl
  | some plan => exact issued (Vive.Core.BitDemand.issued h) unq mem rfl ordinary

abbrev Worker (g : Checked) (root : String) (opts : Optimizer.Options) (ctx : EffectContext) (w : Optimizer.Procedure) :=
  Produced (contextOf w.proc ((assumptions g root opts ctx).arguments w.proc.decl.name)) w.bitDemand

theorem planned (ran : Optimizer.run graph root fresh policy opts ctx = .ok result_)
    (unique : Unique result_.graph) (mem : w ∈ result_.procedures) (ordinary : w.proc.decl.nativeLeaf.isNone) :
    Worker result_.graph root opts ctx w := by
  rw [Worker,assumptions,←Optimizer.run_effects ran,(Optimizer.run_words ran mem).1]
  exact program unique (CallBounds.planned (Optimizer.run_planned ran mem).1).1 ordinary

theorem prepared {w : Optimizer.Procedure}
    (ran : Native.Lowering.prepare graph root names observe_ fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (unique : Unique l.graph) (belongs : ∃ frame ∈ l.workerFrames, w = frame.toProcedure)
    (ordinary : w.proc.decl.nativeLeaf.isNone) :
    Worker l.graph root opts {lookup := imports,isCallback := abi.isCallback} w := by
  obtain ⟨pr,done,eq,_,members⟩ := Native.Bounds.prepared_workers ran
  obtain ⟨f,mem,rfl⟩ := belongs
  rw [eq] at unique ⊢
  exact planned done unique (members f mem) ordinary

theorem Produced.closed (h : Produced c plan) :
    ∃ ins exits, let r := answer c ins exits
      Solution c ins exits r.1 r.2 ∧ WordFacts.Accurate c r.2 ∧ (plan = {} ∨ Projected c r.1 plan) := by
  rcases h with blank | ⟨ins,exits,rfl⟩
  · refine ⟨{},fun _ _ => all,?_,?_,.inl blank⟩
    · exact (sound _ _ _).1
    · exact (sound _ _ _).2
  · exact ⟨ins,exits,(sound _ _ _).1,(sound _ _ _).2,.inr (projected _ _ _)⟩

end ViveProofs.Optimization.BitDemand.Worklist
