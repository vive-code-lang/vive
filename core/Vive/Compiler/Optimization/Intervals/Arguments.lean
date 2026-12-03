-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Intervals.History
import Vive.Compiler.Optimization.Retention
import Vive.Core.Optimize.Elision.Provider

/-! Each word at a prepared call position comes from its corresponding
    physical argument, even if other positions are windows. -/
namespace Vive.Compiler.Optimization.Intervals
open Core Reference

def parameters (r : Row) (args : List Nat) : Row :=
  args.zipIdx.filterMap fun (i,j) =>
    let interval := bound r (.reg i)
    if interval == {} then none else some (j,interval)

private theorem read_iff {s : Slots} : readArg s (.reg i) = .ok v ↔ s[i]? = some (some (.word v)) := by
  simp only [readArg,liveAt]
  cases s[i]? with
  | none => simp [bind,Except.bind]
  | some k =>
    cases k with
    | none => simp [bind,Except.bind]
    | some x => cases x <;> simp [bind,Except.bind,pure,Except.pure]

theorem invoked (h : Holds r s) (call_ : prepareCall s args windows = .ok (some (actual,parents))) :
    Holds (parameters r args) (entrySlots q actual) := by
  intro p mp v hread
  obtain ⟨⟨i,j⟩,member,some_⟩ := List.mem_filterMap.mp mp
  dsimp only at some_
  split at some_ <;> try contradiction
  cases some_
  have orig : args[j]? = some i := List.mem_zipIdx_iff_getElem?.mp member
  have inside : j < actual.size := by rw [prepare_size call_]; exact (List.getElem?_eq_some_iff.mp orig).1
  have got : actual[j]? = some (some (.word v)) := by
    have val := read_iff.mp hread
    simpa only [entrySlots,Array.getElem?_append_left inside] using val
  obtain ⟨i',found,used⟩ := prepare_whole_source call_ (by simp) got
  cases Option.some.inj (orig.symm.trans found)
  have read : readArg s (.reg i) = .ok v := by
    apply read_iff.mpr
    rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at used
    cases hit : s[i]? <;> simp [hit] at used ⊢
    exact used
  exact h.read read

theorem launch {mode : Assumptions} (his : Provider.History g policy (mode.grant g) q start pc s) (at_ : Provider.LaunchPC q pc i) :
    Analysis.Visit (CallFrame.SizedStep (Optimization.preserved g mode).get q policy) start i s := by
  have path := Optimization.visited his
  cases at_
  · exact path
  · rename_i name ts xs no left
    exact path.next ⟨.call left true (fun _ _ => rfl),rfl⟩

end Vive.Compiler.Optimization.Intervals
