-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Demand.Legacy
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

def Linked (p : CheckedProc) (bound : StoredWord.Plan p) (homes : Std.HashSet Nat) (mask : Mask) :=
  Law p bound mask ∧ ∀ i, homes.contains i = narrow mask i

def Chosen (q : Optimizer.Procedure) := ∃ mask, Linked q.proc q.storedWords q.lowWords mask

private theorem mem (c : Certificate p bound) (i : Nat) : c.locals.contains i = narrow c.mask i := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,Certificate.locals,List.mem_filter,List.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  by_cases size : i < c.mask.size
  · exact size
  · rw [narrow,getElem?_neg c.mask i size] at h
    contradiction

private theorem disabled (bound : StoredWord.Plan p) : Linked p bound (.ofList []) #[] := by
  exact ⟨.full,fun i => by simp [Std.HashSet.contains_ofList,narrow]⟩

private theorem chosen (c : Certificate p bound) : Linked p bound (.ofList c.locals) c.mask :=
  ⟨.demand c,fun i => (Std.HashSet.contains_ofList ..).trans (mem c i)⟩

private theorem fallback (bound : StoredWord.Plan p) : ∃ mask, Linked p bound (.ofList (LowWord.select p)) mask := by
  by_cases empty : LowWord.select p = []
  · rw [empty]
    exact ⟨_,disabled bound⟩
  · exact ⟨Legacy.mask p,.demand (Legacy.certificate bound empty),fun i => by
      rw [Std.HashSet.contains_ofList,Legacy.chosen]⟩

private theorem selection (p : CheckedProc) (b : StoredWord.Plan p) (joined : Bool) :
    let low := if joined then [] else LowWord.select p
    let storage := if joined then low else (WordDemand.analyze p b).elim low fun c =>
      if low.all (narrow c.mask) then c.locals else low
    ∃ mask, Linked p b (.ofList storage) mask := by
  cases joined
  · simp only [Bool.false_eq_true,↓reduceIte]
    cases WordDemand.analyze p b with
    | none => exact fallback b
    | some c =>
      simp only [Option.elim_some]
      split
      · exact ⟨_,chosen c⟩
      · exact fallback b
  · exact ⟨_,disabled b⟩

theorem planned (ran : Optimizer.run graph root fresh policy options ctx = .ok result_)
    (member : w ∈ result_.procedures) : Chosen w := by
  obtain ⟨⟨called,choices⟩,_,done⟩ := Result.bind_ok ran
  cases done
  dsimp only at member
  split at member
  next =>
    obtain ⟨_,fromPlan,rfl⟩ := List.mem_map.mp member
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp fromPlan
    exact selection _ _ _
  next =>
    obtain ⟨_,fromWorker,rfl⟩ := List.mem_map.mp member
    obtain ⟨_,fromPlan,rfl⟩ := List.mem_map.mp fromWorker
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp fromPlan
    exact selection _ _ _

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
