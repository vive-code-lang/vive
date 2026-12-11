-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.Effects
import Vive.Core.Optimize.ImportBody
import Vive.Core.Optimize.TableScans.Execution

/-! Semantics of one selected literal table call. The callee has a
    single argument and its sole operation is the table lookup. -/

namespace Vive.Compiler.Correspondence.Iteration
open Core Reference Frame.Order

theorem Table.reply (a : Table g n) (read : readArg s (.reg i) = .ok index)
    (response : Reply g policy (invocation s n [] [i] []) ok out) :
    let value := a.words[index.toNat]?
    ok = value.isSome ∧ out[0]! = some (.word (value.getD index)) := by
  obtain ⟨_,pc,path,ret⟩ := response.plain a.target a.accessor.ordinary
  have held := word_slot read
  let slots := entrySlots a.worker #[some (.word index)]
  have pick : readArg slots (.reg 0) = .ok index := by
    simp [slots,entrySlots,readArg,liveAt,bind,Except.bind,pure,Except.pure]
  simp only [List.map_cons,List.map_nil,held] at path
  obtain ⟨outcome,frame⟩ := a.accessor.history pick path.toRaw ret
  refine ⟨outcome,?_⟩
  cases value : a.accessor.table.words[index.toNat]? <;>
    simp [words,value,frame,slots,entrySlots]

private theorem Table.returnedFrame (a : Table g n) (read : readArg s (.reg i) = .ok index)
    (ran : Performs g dec policy s (.call n [] [i] []) sample ok t) :
    let value := a.words[index.toNat]?
    ok = value.isSome ∧ t = s.set! i (some (.word (value.getD index))) := by
  cases ran with
  | primitive run => contradiction
  | scheduled effect => cases effect
  | denied h => contradiction
  | returned response =>
    obtain ⟨outcome,held⟩ := a.reply read response
    exact ⟨outcome,by simp [moveArgs,restoreArgs,List.zipIdx,held]⟩

theorem Table.call (a : Table g n) (read : readArg s (.reg i) = .ok index) (fits : i < s.size)
    (ran : Performs g dec policy s (.call n [] [i] []) sample ok t) :
    let value := a.words[index.toNat]?
    ok = value.isSome ∧ readArg t (.reg i) = .ok (value.getD index) := by
  obtain ⟨status,rfl⟩ := a.returnedFrame read ran
  exact ⟨status,read_index fits _⟩

/-- Given a literal SSA key equal to the live word, the folded
    instruction agrees with the lookup call on its edge and frame. -/
theorem Table.constantRead (a : Table g n) (caller : CheckedProc)
    (ssa : caller.graph.valueAt? pc slot = some (.literal index))
    (read : readArg s (.reg slot) = .ok index) (fits : slot < s.size)
    (ran : Performs g dec policy s (.call n [] [slot] []) sample ok t) :
    match Optimizer.ImportBody.constantRead? caller a.accessor.table pc [slot] yes no with
    | some (.jump dst) => dst = no ∧ ok = false ∧ t = s
    | some (.step op dst _) => dst = yes ∧ ok = true ∧ runOp policy s mem op = .ok ⟨true,t,mem⟩
    | _ => False := by
  obtain ⟨outcome,rfl⟩ := a.returnedFrame read ran
  cases val : a.accessor.table.words[index.toNat]? <;>
    simp [Optimizer.ImportBody.constantRead?,ssa,val,words,outcome,runOp,readArg,bind,pure,Except.bind,Except.pure]
  rw [←word_slot read]
  simp [Array.setIfInBounds,fits,getElem!_pos s slot fits]

theorem Literal.call (a : Literal) (known : a.matchesWorker g symbol_) (read : readArg s (.reg i) = .ok index)
    (fits : i < s.size) (ran : Performs g dec policy s (.call symbol_ [] [i] []) sample ok t) :
    let value := a.words[index.toNat]?
    ok = value.isSome ∧ readArg t (.reg i) = .ok (value.getD index) := by
  cases worker : Table.read g symbol_ with
  | none => simp [matchesWorker,worker] at known
  | some table =>
    simp only [matchesWorker,worker,Option.map_some,Option.some.injEq] at known
    have same : table.words = a.words := Option.some.inj known
    simpa only [same] using table.call read fits ran

end Vive.Compiler.Correspondence.Iteration
