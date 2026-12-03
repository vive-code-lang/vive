-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.State

/-! Dropping an owner changes the working bank value and records
a close. The slot, memory and final receipt derive from the ordinary
release step. The saved stack and bank identity survive the close. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
private instance : Inhabited System.Row := ⟨System.Row.empty 0⟩

def close (r : System.Row) := r.close?.getD r
def changes (proc : CheckedProc) (rows : Rows) : Op → Rows
  | .drop d => if proc.decl.slots[d]!.ty == .owner then rows.set! d (close rows[d]!) else rows
  | _ => rows

theorem key_close : key (close r) = key r := by
  unfold close System.Row.close?
  cases r.val <;> rfl

theorem keys_set (r : System.Row) : keys (rows.set! i r) = (keys rows).set i (key r) := by
  simp [keys,Array.set!_eq_setIfInBounds,List.map_set]

private theorem closed (ls : Rows) (i : Nat) : keys (ls.set! i (close ls[i]!)) = keys ls := by
  rw [keys_set,key_close]
  by_cases h : i < ls.size
  · have valid : i < (keys ls).length := by simpa using h
    have same : (keys ls)[i] = key ls[i]! := by simp [keys,getElem!_pos ls i h]
    rw [←same,List.set_getElem_self]
  · apply List.set_eq_of_length_le
    simpa using h

theorem changes_keeps : keys (changes proc rows op) = keys rows := by
  unfold changes
  split
  · split <;> first | exact closed .. | rfl
  · rfl

theorem drop_step {proc : Context} {pc : Nat} (site : proc.proc.code[pc]? = some (.step (.drop d) y n)) :
    (Scheduler.active p cfg policy (atFrame proc pc s held rows) w).toOption =
      (runOp policy s w.memory (.drop d)).toOption.bind fun e =>
        state proc (if e.ok then y else n) e.slots held (changes proc.proc rows (.drop d)) {w with memory := e.mem} := by
  simp only [atFrame,Scheduler.active,Interleaving.hit site,Scheduler.advanceFrame,Machine.advance,site,
    Scheduler.allocation?]
  by_cases tag : (proc.proc.decl.slots[d]?.getD default).ty = .owner <;>
    cases run : runOp policy s w.memory (.drop d) <;>
    simp [run,tag,state,changes,atFrame,bind,Except.bind,pure,Except.pure,close,Except.toOption]

end Vive.Compiler.Optimization.Banks
