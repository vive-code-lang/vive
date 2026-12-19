-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.WordDemandBounds
import ViveProofs.Renderer.Procedures

/-! Selection of low word storage in the actual optimizer, from
    each candidate through the emitted worker frame. -/
namespace ViveProofs.Renderer.Words.Demand
open Vive.Core

open Native WordDemand
variable {p : CheckedProc} {bound : StoredWord.Plan p} {mask : Mask}

/-- The emitter can use the full carrier throughout, or it can
    rely on the verified use-site transfer rules for its locals. -/
inductive Law (p : CheckedProc) (bound : StoredWord.Plan p) : Mask → Prop where
  | full : Law p bound #[]
  | demand (c : Certificate p bound) : Law p bound c.mask

def Linked (p : CheckedProc) (bound : StoredWord.Plan p) (homes : WordNarrow.Selection) (mask : Mask) :=
  Law p bound mask ∧ ∀ i, homes.contains i = narrow mask i

def Chosen (q : Optimizer.Procedure) := ∃ mask, Linked q.proc q.storedWords q.lowWords mask

private theorem selection (p : CheckedProc) (b : StoredWord.Plan p) (joined : Bool) :
    let mask := if joined then #[] else (WordDemand.analyze p b).elim #[] (·.mask)
    Linked p b ⟨0,mask⟩ mask := by
  refine ⟨?_,fun i => by simp [WordNarrow.Selection.contains,WordNarrow.Selection.marked,narrow]⟩
  cases joined
  · cases WordDemand.analyze p b with
    | none => exact .full
    | some c => exact .demand c
  · exact .full

theorem planned (ran : Optimizer.run graph root fresh policy options ctx = .ok result_)
    (member : w ∈ result_.procedures) : Chosen w := by
  obtain ⟨⟨called,choices⟩,_,done⟩ := Result.bind_ok ran
  cases done
  dsimp only at member
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
  exact ⟨_,selection _ _ _⟩

theorem prepared (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (member : f ∈ l.workerFrames) : Chosen (l.emitter f).toProcedure := by
  obtain ⟨pr,optimized,_,frames⟩ := Selection.preparedFrames ran
  rw [frames] at member
  exact planned optimized (Optimizer.Workers.frames_member member)

theorem Chosen.formal (h : Chosen w) (formal : i < w.proc.decl.args.length) : w.lowWords.contains i = false := by
  obtain ⟨mask,rules,link⟩ := h
  rw [link]
  cases rules with
  | full => simp [narrow]
  | demand c => exact c.formal formal

theorem Law.unhandled {pc : Nat} (h : Law p bound mask)
    (site : p.code[pc]? = some (.step op yes no)) (stop : WordDemand.reads op = none) : mask = #[] := by
  cases h with
  | full => rfl
  | demand c =>
    obtain ⟨_,found,_⟩ := c.reads_at site
    rw [stop] at found
    contradiction

/-- Calls can observe and replace a mutable home on either exit.
    A caller therefore carries every private local at full width. -/
theorem Chosen.caller {pc : Nat} (h : Chosen w)
    (site : w.proc.code[pc]? = some (.step (.call name ts args windows) yes no)) (slot : Nat) :
    w.lowWords.contains slot = false := by
  obtain ⟨mask,rules,link⟩ := h
  rw [link,rules.unhandled site rfl]
  simp [narrow]

end ViveProofs.Renderer.Words.Demand
