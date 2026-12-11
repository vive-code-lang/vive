-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.WordDecisions
import Vive.Core.Native.Instructions
import ViveProofs.Renderer.Words.Branches
import ViveProofs.Renderer.Operands.Control
import ViveProofs.Renderer.Statement

/-! A planned ordinary comparison at a reached PC jumps to exactly
    the label chosen by the reference operands. -/
namespace ViveProofs.Renderer.Words.Decisions
open Vive Vive.Core Reference Native
open Vive.Compiler.Optimization

private theorem previous (path : Provider.History p policy supplied proc start pc s) (inside : pc ≠ 0) :
    ∃ pred slots, Provider.History p policy supplied proc start pred slots ∧ RawStep proc policy pred slots pc s := by
  cases path with
  | entry => contradiction
  | jump prior atPC => exact ⟨_,_,prior,.jump atPC⟩
  | op prior atPC raw => exact ⟨_,_,prior,.op atPC raw⟩
  | scheduled prior atPC obs => exact ⟨_,_,prior,.scheduled atPC obs⟩
  | denied prior atPC eligible => exact ⟨_,_,prior,.denied atPC (Provider.mayDeny eligible)⟩
  | windowRefused prior atPC _ => exact ⟨_,_,prior,.windowRefused atPC⟩
  | call prior atPC _ _ _ _ | native prior atPC _ _ _ _ => exact ⟨_,_,prior,.call atPC _ _⟩

theorem source {l : Lowering} {w : Optimizer.Procedure} {mode : Assumptions}
    (checked : WordDecisions.inspect l root mode = .ok count)
    (member : ∃ frame ∈ l.workerFrames, w = frame.toProcedure)
    (site : w.proc.code[pc]? = some (.step (.cmp cmp x y) yes no))
    (fixed : w.wordDecision? pc cmp x y = some take)
    (entry : l.graph.findProc? root = some first)
    (entered : Provider.Arrival l.graph policy (mode.grant l.graph) first initial w.proc start)
    (path : Provider.History l.graph policy (mode.grant l.graph) w.proc start pc s)
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) : cmp.eval a b = take := by
  have ok := WordDecisions.verified checked member site fixed
  simp only [WordDecisions.valid,WordDecisions.splitCases,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with (((⟨rfl,eq⟩|short)|facts)|gap)|(⟨⟨rfl,rfl⟩,sum⟩|split_)
  · cases Except.ok.inj (left.symm.trans right)
    cases cmp <;> simpa [IR.Cmp.eval] using eq
  · exact w.storedWords.comparison_on_visit path.toRaw short left right
  · obtain ⟨fs,found,holds⟩ := Intervals.Program.visit entry entered path
    change (Intervals.Program.facts l.graph root mode w.proc pc).all _ = true at facts
    simp [found] at facts
    exact holds.choose facts left right
  · exact Branches.decided gap path.toRaw left right
  · obtain ⟨pred,t,prior,edge⟩ := previous path (by intro h; simp [ScalarC.Branches.followsAdd,h] at sum)
    rw [IR.Cmp.eval,decide_eq_true_eq]
    apply Branches.monotoneStep sum edge _ left right
    intro u v a b ok_ rx ry
    have found : ∃ fs, Intervals.Holds fs t ∧ WordDecisions.room u v fs := by
      rcases Bool.or_eq_true_iff.mp ok_ with single|many
      · change (Intervals.Program.facts l.graph root mode w.proc pred).all _ = true at single
        obtain ⟨fs,at_,valid⟩ := Intervals.Program.visit entry entered prior
        exact ⟨fs,valid,by simpa [at_] using single⟩
      · exact Intervals.Partition.tested many prior
    obtain ⟨fs,h,safe⟩ := found
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add (h.read rx).upper (h.read ry).upper) (of_decide_eq_true safe))
  · obtain ⟨_,h,chosen⟩ := Intervals.Partition.tested split_ path
    exact h.choose (beq_iff_eq.mp chosen) left right

theorem emits {e : Emitter} {gate : Option (GuardedAccess e.proc e.elisions.descriptors)} {fp window : Bool}
    (fixed : e.toProcedure.wordDecision? pc cmp x y = some take) :
    Instructions.emitOp e plans pc (.cmp cmp x y) yes no body gate fp window =
      .ok (C.go (if take then yes else no)) := by
  dsimp only [Instructions.emitOp, Emitter.wordComparison]
  rw [fixed]
  rfl

theorem target {l : Lowering} {w : WorkerPlan} {mode : Assumptions}
    {gate : Option (GuardedAccess w.proc w.elisions.descriptors)} {fp window : Bool}
    (checked : WordDecisions.certify l root = .ok (count,mode))
    (selected : w ∈ (l.planWorkers reader_ kernels).workers)
    (site : w.proc.code[pc]? = some (.step (.cmp cmp x y) yes no))
    (fixed : w.toProcedure.wordDecision? pc cmp x y = some take)
    (entry : l.graph.findProc? root = some first)
    (entered : Provider.Arrival l.graph policy (mode.grant l.graph) first initial w.proc start)
    (path : Provider.History l.graph policy (mode.grant l.graph) w.proc start pc s)
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) :
    Instructions.emitOp (variantFrame variant w.toEmitter) plans pc (.cmp cmp x y) yes no body gate fp window =
      .ok (C.go (if cmp.eval a b then yes else no)) := by
  rw [source (WordDecisions.certified checked) (WordDecisions.selected (variant := variant) selected) site fixed entry entered path left right]
  exact emits fixed

/-- Whenever the reference instruction steps in a live frame, both it
    and the ordinary emitter transfer control to the planned successor. -/
theorem step {l : Lowering} {w : WorkerPlan} {mode : Assumptions}
    {gate : Option (GuardedAccess w.proc w.elisions.descriptors)} {fp window : Bool}
    (checked : WordDecisions.certify l root = .ok (count,mode))
    (selected : w ∈ (l.planWorkers reader_ kernels).workers)
    (site : w.proc.code[pc]? = some (.step (.cmp cmp x y) yes no))
    (fixed : w.toProcedure.wordDecision? pc cmp x y = some take)
    (entry : l.graph.findProc? root = some first)
    (given : Provider.Supplies l.graph oracle (mode.grant l.graph))
    (path : Provider.Prefix l.graph policy oracle first args m st ⟨w.proc,pc,s⟩ stack mem host)
    (ran : Machine.advance l.graph policy ⟨w.proc,pc,s⟩ stack mem = .ok out) :
    let dst := if take then yes else no
    out = .next ⟨w.proc,dst,s⟩ stack mem ∧
      Instructions.emitOp (variantFrame variant w.toEmitter) plans pc (.cmp cmp x y) yes no body gate fp window =
        .ok (C.go dst) := by
  obtain ⟨_,saved,hist⟩ := path.current given
  simp only [Machine.advance,site] at ran
  obtain ⟨_,op,next⟩ := Result.bind_ok ran
  obtain ⟨a,left,more⟩ := Result.bind_ok op
  obtain ⟨b,right,done⟩ := Result.bind_ok more
  cases done
  cases next
  have same := source (WordDecisions.certified checked) (WordDecisions.selected (variant := variant) selected)
    site fixed entry (Provider.Arrival.saved .root saved) hist left right
  rw [same]
  exact ⟨rfl,emits fixed⟩

theorem parses (next : Nat) :
    Lexer.Lexed (Statement.plain uses (C.go next)) (Operands.labels next) ∧
    Vive.C.Scalar.Parser.jump (Operands.labels next ++ rest) = some (C.label next,rest) := by
  refine ⟨?_,Operands.target next rest⟩
  simpa only [C.go,Statement.jump] using Operands.control next

end ViveProofs.Renderer.Words.Decisions
