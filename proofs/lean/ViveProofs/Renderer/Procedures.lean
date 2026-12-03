-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.BoundsProof
import ViveProofs.Renderer.Selection

/-! Worker selection carries the complete optimized procedure list
    into the C renderer, in the same order. -/
namespace ViveProofs.Renderer.Selection
open Vive.Core Native

theorem planned (p : Checked) : (CallBounds.plan p).map (·.proc) = p.procs := by
  rw [CallBounds.plan,List.map_map]
  apply Eq.trans _ (List.map_id' _)
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply]
  conv => lhs; arg 1; whnf
  cases q.decl.nativeLeaf.isSome <;> dsimp only [Id.run,bind,pure,Id.instMonad]
  all_goals repeat' first | rfl | split

theorem optimized (ran : Optimizer.run graph root fresh policy options ctx = .ok result) :
    result.procedures.map (·.proc) = result.graph.procs := by
  apply Eq.trans _ (planned result.graph)
  obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok ran
  cases done
  dsimp only
  split <;> simp only [List.map_map]
  all_goals
    change List.map _ ((CallBounds.plan _).map _) = _
    rw [List.map_map]
    rfl

theorem preparedFrames (ran : Lowering.prepare graph entry names observe fresh loans layout inputs policy opts separate imports abi = .ok l) :
    ∃ pr, Optimizer.run graph entry fresh policy opts {lookup := imports, isCallback := abi.isCallback} = .ok pr ∧
      l.graph = pr.graph ∧ l.workerFrames = Optimizer.Workers.frames pr.graph pr.procedures l.inputs l.frames.banked
        l.faulty (l.fpEnvironment && l.admittedByteLoans) := by
  obtain ⟨pr,computed,eq,_⟩ := Bounds.prepared_program ran
  refine ⟨pr,computed,eq,?_⟩
  unfold Lowering.prepare at ran
  cases binding : abi.cBinding? <;> rw [binding] at ran <;> obtain ⟨_,_,h⟩ := Result.bind_ok ran
  all_goals
    obtain ⟨other,run,h⟩ := Result.bind_ok h
    cases Except.ok.inj (computed.symm.trans run)
    split at h <;> obtain ⟨_,_,h⟩ := Result.bind_ok h
    all_goals
      dsimp only at h
      generalize Vive.HostView.ABI.cBinding? _ = next at h
      cases next <;> obtain ⟨_,_,h⟩ := Result.bind_ok h
      all_goals
        obtain ⟨_,_,done⟩ := Result.bind_ok h
        cases done
        rfl

theorem prepared (ran : Lowering.prepare graph entry names observe fresh loans layout inputs policy opts separate imports abi = .ok l) :
    l.workerFrames.map (·.proc) = l.graph.procs := by
  obtain ⟨pr,computed,eq,frames⟩ := preparedFrames ran
  rw [eq,←optimized computed,frames]
  simp only [Optimizer.Workers.frames,List.map_map]
  rfl

theorem workers (l : Lowering) :
    (l.planWorkers words kernels).workers.map (·.proc) = l.workerFrames.map (·.proc) := by
  unfold Lowering.planWorkers Optimizer.Workers.select
  simp only [List.map_map]
  rfl

theorem selected (ran : Lowering.prepare graph entry names observe fresh loans layout inputs policy opts separate imports abi = .ok l) :
    (l.planWorkers words kernels).workers.map (·.proc) = l.graph.procs :=
  (workers l).trans (prepared ran)

/-- Every procedure in the optimized graph has a fallback frame
    available to the C renderer. -/
theorem covered (ran : Lowering.prepare graph entry names observe fresh loans layout inputs policy opts separate imports abi = .ok l)
    (member : q ∈ l.graph.procs) :
    ∃ w ∈ (l.planWorkers words kernels).workers, w.proc = q ∧ (Has .ordinary w ∨ Has .checked w) := by
  rw [←prepared ran] at member
  obtain ⟨f,frame,rfl⟩ := List.mem_map.mp member
  exact procedure l frame

end ViveProofs.Renderer.Selection
