-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Compiler.Optimization.Intervals.History
import Vive.Compiler.Optimization.Retention
import Vive.Core.Optimize.Elision.Provider

/-! Each word at a prepared call position comes from its corresponding
    physical argument, even if other positions are windows. -/
namespace Vive.Compiler.Optimization.Intervals
open Core Reference

def parameters (r : Row) (args : List Nat) : Row :=
  Analysis.Indexed.filterMap args fun j i =>
    let interval := bound r (.reg i)
    if interval == {} then none else some (j,interval)

theorem invoked (h : Holds r s) (call_ : prepareCall s args windows = .ok (some (actual,parents))) :
    Holds (parameters r args) (entrySlots q actual) := by
  intro p mp v hread
  obtain ⟨⟨i,j⟩,member,some_⟩ := List.mem_filterMap.mp mp
  dsimp only at some_
  split at some_ <;> try contradiction
  cases some_
  have orig : args[j]? = some i := List.mem_zipIdx_iff_getElem?.mp member
  have inside : j < actual.size := by rw [prepare_size call_]; exact (List.getElem?_eq_some_iff.mp orig).1
  obtain ⟨item,slot,value⟩ := Result.bind_ok hread
  have whole : ∀ view, item ≠ .byteView view := by intro view eq; subst item; contradiction
  have got : actual[j]? = some (some item) := by
    simpa only [entrySlots_arg inside] using Slots.present.mp (liveAt_iff.mp slot)
  obtain ⟨i',found,used⟩ := prepare_whole_source call_ whole got
  cases Option.some.inj (orig.symm.trans found)
  apply h.integer (a:=.reg i) (v:=v)
  simpa [readInteger,liveAt_iff.mpr used,bind,Except.bind] using value

theorem launch {mode : Assumptions} (his : Provider.History g policy (mode.grant g) q start pc s) (at_ : Provider.LaunchPC q pc i) :
    Analysis.Visit (CallFrame.SizedStep (Optimization.preserved g mode).get q policy) start i s := by
  have path := Optimization.visited his
  cases at_
  · exact path
  · rename_i name ts xs no left
    exact path.next ⟨.call left true (fun _ _ => rfl),rfl⟩

end Vive.Compiler.Optimization.Intervals
