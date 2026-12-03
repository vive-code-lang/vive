-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Saved

/-! Moving a slot exchanges the two physical banks. Mark both
positions as possibly holding a saved word after the exchange. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {a b : Context} {s : Slots} {ls rs : Rows} {src dst : Nat}
private instance : Inhabited System.Row := ⟨System.Row.empty 0⟩

def swapped (ls : Rows) (src dst : Nat) := (ls.set! src ls[dst]!).set! dst ls[src]!

theorem move_tick (site : a.proc.code[pc]? = some (.step (.move src dst) y n)) :
    tick p cfg policy i (state a pc s held ls w) =
      (runOp policy s w.memory (.move src dst)).toOption.bind fun e =>
        state a (if e.ok then y else n) e.slots held (swapped ls src dst) {w with memory := e.mem} := by
  rw [active_tick]
  simp [atFrame,Scheduler.active,hit site,Scheduler.advanceFrame,Machine.advance,site,allocation?,bind,Except.bind,pure,Except.pure]
  cases runOp policy s w.memory (.move src dst) <;> rfl

theorem swap_keys (same : keys ls = keys rs) : keys (swapped ls src dst) = keys (swapped rs src dst) := by
  simp only [swapped,keys_set,same,read_key same]

theorem Empty.swap (was : Empty (keys ls) full) : Empty (keys (swapped ls src dst)) (src :: dst :: full) := by
  intro i row absent hit
  simp only [List.mem_cons,not_or] at absent
  simp only [swapped,keys_set,List.getElem?_set_ne (Ne.symm absent.1),List.getElem?_set_ne (Ne.symm absent.2.1)] at hit
  exact was _ _ absent.2.2 hit

theorem exchange (h : Match env policy a.proc b.proc pc full s ls rs)
    (before : a.proc.code[pc]? = some (.step (.move src dst) y n))
    (after : b.proc.code[pc]? = some (.step (.move src dst) y n)) :
    Move env p q cfg policy i j a b pc s held ls rs w := by
  left
  rw [move_tick before,move_tick after]
  cases ran : runOp policy s w.memory (.move src dst) with
  | error _ => exact .error
  | ok e =>
    have edge := h.seen.next after (runOp_successor ran)
    have len := run_size ran
    exact .next ⟨edge,len.trans h.width,by simpa [swapped] using len.trans h.banks,swap_keys h.same,h.fresh.swap,h.history.step (.op after ran)⟩

end Vive.Compiler.Optimization.Banks
