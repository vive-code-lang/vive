-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.Effects

/-! Semantics of one selected literal table call. The callee has a
    single argument and its sole operation is the table lookup. -/

namespace Vive.Core.TableScans
open Reference

private def update (s : Slots) (i : Nat) (value : Option UInt64) :=
  (value.map fun w => s.set! i (some (.word w))).getD s

private theorem Lookup.step (a : Lookup proc) (read : readArg s (.reg 0) = .ok index)
    (next : RawStep proc policy 0 s dst out) :
    let value := a.table.words[index.toNat]?
    proc.code[dst]? = some (.ret value.isSome) ∧ out = update s 0 value := by
  cases next with
  | jump site | windowRefused site | call site _ _ => simp [a.load] at site
  | op site ran =>
    rw [a.load] at site
    cases Option.some.inj site
    cases val : a.table.words[index.toNat]? <;>
      simp [runOp,read,val,bind,Except.bind,pure,Except.pure] at ran <;>
      cases ran <;> simp [a.hit,a.miss,update]
  | denied site why | scheduled site why =>
    rw [a.load] at site
    cases Option.some.inj site
    cases why

theorem Lookup.history (a : Lookup proc) (read : readArg s (.reg 0) = .ok index)
    (ran : Analysis.Visit (RawStep proc policy) s pc out) (ret : proc.code[pc]? = some (.ret ok)) :
    let value := a.table.words[index.toNat]?
    ok = value.isSome ∧ out = (value.map fun w => s.set! 0 (some (.word w))).getD s := by
  let value := a.table.words[index.toNat]?
  have visit : (pc = 0 ∧ out = s) ∨
      (proc.code[pc]? = some (.ret value.isSome) ∧ out = update s 0 value) := by
    clear ret
    induction ran with
    | entry => exact .inl ⟨rfl,rfl⟩
    | next _ edge ih =>
      rcases ih with ⟨rfl,rfl⟩ | ⟨halt,_⟩
      · exact .inr (a.step read edge)
      · cases edge <;> simp [halt] at *
  rcases visit with ⟨rfl,_⟩ | ⟨halt,held⟩
  · rw [a.load] at ret
    cases ret
  · simpa [ret,update] using And.intro halt held

end Vive.Core.TableScans

namespace Vive.Compiler.Correspondence.Iteration
open Core Reference Frame.Order

private theorem slot_of_read (read : readArg s (.reg i) = .ok index) : s[i]! = some (.word index) := by
  obtain ⟨v,held,done⟩ := Result.bind_ok read
  cases v <;> cases done
  simp only [liveAt] at held
  split at held
  · cases held
    by_cases fits : i < s.size
    · simp_all [getElem!_pos]
    · simp [Array.getElem?_eq_none (Nat.le_of_not_gt fits)] at *
  · contradiction

theorem Table.reply (a : Table g n) (read : readArg s (.reg i) = .ok index)
    (response : Reply g policy (invocation s n [] [i] []) ok out) :
    let value := a.words[index.toNat]?
    ok = value.isSome ∧ out[0]! = some (.word (value.getD index)) := by
  obtain ⟨_,pc,path,ret⟩ := response.plain a.target a.accessor.ordinary
  have held := slot_of_read read
  let slots := entrySlots a.worker #[some (.word index)]
  have pick : readArg slots (.reg 0) = .ok index := by
    simp [slots,entrySlots,readArg,liveAt,bind,Except.bind,pure,Except.pure]
  simp only [List.map_cons,List.map_nil,held] at path
  obtain ⟨outcome,frame⟩ := a.accessor.history pick path.toRaw ret
  refine ⟨outcome,?_⟩
  cases value : a.accessor.table.words[index.toNat]? <;>
    simp [words,value,frame,slots,entrySlots]

theorem Table.call (a : Table g n) (read : readArg s (.reg i) = .ok index) (fits : i < s.size)
    (ran : Performs g dec policy s (.call n [] [i] []) sample ok t) :
    let value := a.words[index.toNat]?
    ok = value.isSome ∧ readArg t (.reg i) = .ok (value.getD index) := by
  cases ran with
  | primitive run => contradiction
  | scheduled effect => cases effect
  | denied h => contradiction
  | returned response =>
    obtain ⟨outcome,held⟩ := a.reply read response
    refine ⟨outcome,?_⟩
    simpa [moveArgs,restoreArgs,List.zipIdx,held] using read_index fits (a.words[index.toNat]?.getD index)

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
