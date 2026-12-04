-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Checking.Policy
import ViveProofs.Inference.Bodies.Checking.Entry

/-! Successful generation supplies its own compatible joint
    source typing. The worklist's installed slots are then
    justified by that typing and preserve the models of the
    program under its written annotations. -/
namespace ViveProofs.Inference.Bodies.Checking
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (specification declarations)
open Setup (Declared Computes Known Admissible)
open ViveProofs.Effects.Generation (Sequence)

theorem build (ctx : Start s work q) (ok : Group.solve work q = .ok rows z) :
    Group.Builds q work ∧ HeadersAt z work.toList ∧ z.env = q.env := by
  obtain ⟨mid,read,done_⟩ := (Group.stages ..).mp ok
  have pack := collect (Sequence.array read) ctx.shape
  have next := Persistence.solve_keeps.success done_
  exact ⟨Group.generates_enabled ctx.ready pack.active,pack.entries.grow next,next.env.trans pack.progress.env⟩

theorem compatible (inc : Output.Includes s fixed) (h : Setup.Admissible s work fixed) : Declarations.Compatible s work := by
  obtain ⟨w,⟨ρ,m,eq⟩,bodies⟩ := Output.inhabited h
  exact Declarations.compatible_iff.mpr ⟨w,⟨ρ,Output.respects inc m,eq⟩,bodies⟩

structure Proved (s : Headers.Schema) (work : Array Work) (q : Problem) : Prop where
  policy : Contracts s work
  evidence : Output.Evidence s work (Declared s) q

theorem produced (form : Plain (specification work env ts) work) (run : Computes work env ext ts rows out) :
    Proved (specification work env ts) work out := by
  let s := specification work env ts
  obtain ⟨c,q,prep,load,read⟩ := run
  have init := start prep form load
  have ins := Setup.installation (Headers.prepared prep).catalog load
  have clean := Setup.fresh prep ins
  obtain ⟨made,headers,e⟩ := build init read
  have admit := (Group.closes made clean).mp ⟨rows,out,read⟩
  have upper : Setup.Admissible s work (Known q) := (Setup.criterion prep ins rfl) ▸ admit
  have inc : Output.Includes s (Known q) := fun _ _ h => Setup.annotated prep ins h
  have exists_ := compatible inc upper
  have proposal_ := Setup.answers (Declarations.supplies form.program exists_) prep load
  have valid : Declarations.Admissible s work := by
    change Known q = Declarations.Proposal s work at proposal_
    rw [proposal_,Declarations.decision] at upper
    exact upper
  have exact_ := Setup.produced prep ins proposal_ init.ready.inputs.captures made read
  rw [Declarations.position] at exact_
  have entries := headers.policies
  rw [exact_,e,Setup.environment prep ins] at entries
  have req := Output.produced_requests made clean read
  have empty := congrArg Problem.templateCalls (Setup.background prep ins)
  exact ⟨entries,valid,exact_,headers.names,req.trans empty⟩

theorem position (src : Plain (specification work env ts) work) (run : Computes work env ext ts rows out) :
    Known out = Declarations.Required (specification work env ts) work :=
  (produced src run).evidence.answers

theorem verifies (h : Plain (specification work env ts) work) :
    Output.Verifies work env ts (Declared (specification work env ts)) := fun ok => (produced h ok).evidence

end ViveProofs.Inference.Bodies.Checking
