-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Worklist.Producer
import ViveProofs.Renderer.ByteAccess.Demand
import Vive.Compiler.Optimization.WordDecisions

namespace ViveProofs.Optimization.BitDemand.Worklist
open Vive.Core SSA
open SSA.WordFacts (Context Cache known wordFacts compare?)
open Vive.Core.BitDemand (Mask Demand propagate)

open Renderer.ByteAccess.Demand (Chosen ReadsDemand selected)
open Native (Emitter)

private theorem Projected.read (h : Projected c d plan) (pc : Nat) (l : ByteLayout) :
    Chosen l (demandAt c d pc) (plan.read pc l) := by
  unfold Vive.Core.BitDemand.Plan.read
  rw [h pc]
  unfold field demandAt
  cases source c pc with
  | none => exact .inl rfl
  | some k =>
    obtain ⟨layout,v⟩ := k
    dsimp only [Option.bind,Option.map,Option.getD]
    cases win : Vive.Core.BitDemand.window? layout (mask d v) with
    | none => exact .inl rfl
    | some f =>
      obtain ⟨_,_,valid⟩ := selected win
      simp only [valid.logical]
      split
      · rename_i eq
        cases eq
        exact .inr win
      · exact .inl rfl

theorem Produced.windows (h : Produced c plan) :
    ∃ ins exits, let out := answer c ins exits
      Solution c ins exits out.1 out.2 ∧ WordFacts.Accurate c out.2 ∧
      ∀ pc l, Chosen l (demandAt c out.1 pc) (plan.read pc l) := by
  obtain ⟨ins,exits,sat,acc,recv⟩ := h.closed
  refine ⟨ins,exits,sat,acc,fun pc l => ?_⟩
  rcases recv with rfl | covered
  · left; simp [Vive.Core.BitDemand.Plan.read]
  · exact covered.read _ _

open Renderer
open Renderer.Statement (plain)
open Reference (readByteView readArg)

theorem nativeLoad {e : Emitter}
    (plan : Produced c e.bitDemand) (reach : ByteAccess.Justified e.toProcedure pc body s)
    (made : Native.Instructions.emitOp e plans pc (.byteLoad dst src idx l) yes no body none fp win = .ok stmt)
    (len : input.length.toNat = view.length) (base : readByteView s src = .ok view)
    (backed : CopyBytes.Backed m view) (position : readArg s idx = .ok input.pos) :
    ∃ ins exits, let out := answer c ins exits
      Solution c ins exits out.1 out.2 ∧ WordFacts.Accurate c out.2 ∧
      ReadsDemand (demandAt c out.1 pc) e dst src (ByteAccess.index e pc (.byteLoad dst src idx l) idx body none)
        l yes no (plain uses stmt) policy s m view input := by
  obtain ⟨ins,exits,sat,acc,win⟩ := plan.windows
  exact ⟨ins,exits,sat,acc,ByteAccess.Demand.justified reach made (win _ _) len base backed position⟩

open Native (WorkerPlan variantFrame Lowering)
open WordFacts.Feedback (assumptions Unique)

/-- The actual emitter for the chosen prepared worker uses the
fixed point's demanded bits when selecting a narrower byte load. -/
theorem workerLoad {w : WorkerPlan}
    (ran : Lowering.prepare graph root names observe_ fresh loans layout inputs policy opts separate imports abi = .ok l)
    (unique : Unique l.graph) (worker : w ∈ (l.planWorkers reader_ kernels).workers) (ordinary : w.proc.decl.nativeLeaf.isNone)
    (reach : ByteAccess.Justified w.toProcedure pc body s)
    (made : Native.Instructions.emitOp (variantFrame variant w.toEmitter) plans pc (.byteLoad dst src idx width) yes no body none fp win = .ok stmt)
    (len : input.length.toNat = view.length) (base : readByteView s src = .ok view)
    (backed : CopyBytes.Backed m view) (position : readArg s idx = .ok input.pos) :
    let c := SSA.WordFacts.contextOf w.proc ((assumptions l.graph root opts {lookup := imports,isCallback := abi.isCallback}).arguments w.proc.decl.name)
    let e := variantFrame variant w.toEmitter
    ∃ ins exits, let out := answer c ins exits
      Solution c ins exits out.1 out.2 ∧ WordFacts.Accurate c out.2 ∧
      ReadsDemand (demandAt c out.1 pc) e dst src (ByteAccess.index e pc (.byteLoad dst src idx width) idx body none)
        width yes no (plain uses stmt) exec s m view input := by
  have source := prepared ran unique (Vive.Compiler.Optimization.WordDecisions.selected (variant := variant) worker) ordinary
  exact nativeLoad source reach made len base backed position

end ViveProofs.Optimization.BitDemand.Worklist
