-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Width.Read
import ViveProofs.Renderer.Words.Narrow
import ViveProofs.Renderer.Procedures

/-! Bounds used at a reached shift. The constant-count pass selects
    private registers for all their writes. The dynamic-count pass
    selects operand bounds at the particular instruction. -/
namespace ViveProofs.Renderer.Words.Width
open Vive.Core Native Reference
open ScalarC.Workers (Formula)
variable {e : Emitter} {slots : Slots} {pc : Nat} {i : Nat} {a : UInt64}

theorem selected_fit (reach : Reachable graph policy root argv initialMem proc pc slots)
    (mem : root ∈ graph.procs) (shape : argv.size = root.decl.args.length) (arity : incomingArity graph proc)
    (used : i ∈ WordNarrow.select graph proc) (read : readArg slots (.reg i) = .ok a) :
    WordNarrow.Fits a := by
  have hit : WordNarrow.shift? (WordNarrow.select graph proc) i 0 = some (.word32 0) := by
    simp only [WordNarrow.shift?,WordNarrow.Selection.contains_iff_mem,used,↓reduceIte]
    rfl
  have eq := (WordNarrow.reference_shift reach mem shape arity read hit).2
  have v := congrArg UInt64.toNat eq
  simp [IR.Bin.eval,UInt64.toNat_shiftRight,UInt32.toNat_shiftRight] at v
  unfold WordNarrow.Fits
  omega

def Scoped (graph : Checked) (q : Optimizer.Procedure) :=
  ∀ i ∈ q.narrowWords, i ∈ WordNarrow.select graph q.proc ∧ incomingArity graph q.proc = true

private theorem picked (mem : i ∈ (if active && (incomingArities graph).agrees proc then WordNarrow.select graph proc else {})) :
    i ∈ WordNarrow.select graph proc ∧ incomingArity graph proc = true := by
  rw [incomingArities_eq] at mem
  split at mem
  · rename_i both
    exact ⟨mem,(Bool.and_eq_true_iff.mp both).2⟩
  · contradiction

theorem planned (ran : Optimizer.run graph root fresh policy options ctx = .ok result_)
    (member : w ∈ result_.procedures) : Scoped result_.graph w := by
  obtain ⟨⟨called,choices⟩,_,done⟩ := Result.bind_ok ran
  cases done
  dsimp only at member
  split at member
  next =>
    obtain ⟨_,fromPlan,rfl⟩ := List.mem_map.mp member
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp fromPlan
    intro i use_
    exact picked use_
  next =>
    obtain ⟨_,fromWorker,rfl⟩ := List.mem_map.mp member
    obtain ⟨_,fromPlan,rfl⟩ := List.mem_map.mp fromWorker
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp fromPlan
    intro i use_
    exact picked use_

theorem prepared (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (member : f ∈ l.workerFrames) : Scoped l.graph (l.emitter f).toProcedure := by
  obtain ⟨pr,optimized,eq,frames⟩ := Selection.preparedFrames ran
  rw [frames] at member
  rw [eq]
  exact planned optimized (Optimizer.Workers.frames_member member)

structure Bounds (e : Emitter) (pc : Nat) (slots : Slots) : Prop where
  literals : ∀ i ∈ e.narrowWords, ∀ v, readArg slots (.reg i) = .ok v → WordNarrow.Fits v
  atSlot : Narrow.Bounded e.storedWords pc slots

theorem bounds (valid : Scoped graph e.toProcedure) (reach : Reachable graph policy root argv initialMem e.proc pc slots)
    (mem : root ∈ graph.procs) (shape : argv.size = root.decl.args.length) : Bounds e pc slots := by
  refine ⟨?_,e.storedWords.upper_bound reach⟩
  intro i used a read
  obtain ⟨selected,arity⟩ := valid i used
  exact selected_fit reach mem shape arity selected read

private theorem cap (found : (v : Option Nat).getD StoredWord.wordMax < n) (hi : n ≤ StoredWord.wordMax) :
    v.any (· < n) = true := by cases v <;> simp_all; omega

theorem caps (h : Emission.smallShift e pc x y) :
    (e.storedWords.upper? pc x).any (· < 2^32) ∧ (e.storedWords.upper? pc y).any (· < 32) := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨cap (of_decide_eq_true l) (by decide),cap (of_decide_eq_true r) (by decide)⟩

end ViveProofs.Renderer.Words.Width
