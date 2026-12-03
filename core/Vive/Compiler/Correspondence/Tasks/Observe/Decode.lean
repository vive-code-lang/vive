-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Observe.Decoder

namespace Vive.Compiler.Correspondence.Tasks.Observe
open Core Reference

open Scheduler (Activation)
open Interleaving.Schedule (run)
open Partition (position)
open Library (word)

variable {a : Activation} {s : Slots}

theorem branch (hit : a.frame.proc.code[at_]? = some (.step (.cmp .eq (.reg status) (.lit check)) yes no))
    (read_ : s[status]? = some (word marker)) :
    Scheduler.step p cfg policy tick w (.active (position a at_ s)) =
      .ok (.active (position a (if marker == check then yes else no) s),w) := by
  have cmp : runOp policy s w.memory (.cmp .eq (.reg status) (.lit check)) =
      .ok ⟨marker == check,s,w.memory⟩ := by
    simp [runOp,readArg,liveAt,read_,word,IR.Cmp.eval,bind,Except.bind,pure,Except.pure]
  exact Partition.Compute.active (a := position a at_ s) .cmp hit cmp

variable {at_ status root : Nat} {outputs : List Nat} {bytes : List UInt64}

/-- A complete set of results selects the lexical continuation
    with every slot intact. -/
theorem Decoder.continues (d : Decoder a.frame.proc at_ status root outputs bytes)
    (hit : s[status]? = some (word 0)) :
    Scheduler.step p cfg policy tick w (.active (position a at_ s)) =
      .ok (.active (position a d.success s),w) := branch d.zero hit

/-- A failed worker refuses the caller before it reads results. -/
theorem Decoder.trapped (d : Decoder a.frame.proc at_ status root outputs bytes)
    (hit : s[status]? = some (word code)) (fail : code ≠ 0) (start : code ≠ 4) (empty : a.stack = []) :
    run p cfg policy (.active (position a at_ s)) w [i,j,k] = .ok (.returned (.returned false s) a.held a.banks,w) := by
  have zero := branch (p := p) (cfg := cfg) (policy := policy) (tick := i) (w := w) d.zero hit
  have four := branch (p := p) (cfg := cfg) (policy := policy) (tick := j) (w := w) d.four hit
  simp [fail,start] at zero four
  simp only [run,zero,four,Reply.returned empty d.refused,bind,Except.bind]

theorem written (writes : Reply.Reports ⟨s,#[]⟩ (root :: outputs) (errorFields root bytes) out)
    (root_ : s[root]? = some cell) : out[root]? = some cell ∧ Published out outputs bytes := by
  constructor
  · simpa [Reply.Atom.get,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,root_] using writes.head
  · simpa [Published,Reply.Reports,Reply.Atom.get,Function.comp_def] using writes.tail

/-- A denied launch publishes the parent's specified error
    words with its original root descriptor. -/
theorem Decoder.publishes (d : Decoder a.frame.proc at_ status root outputs bytes)
    (hit : s[status]? = some (word 4)) (root_ : s[root]? = some cell)
    (size : s.size = Reply.width a.frame.proc) (empty : a.stack = []) (clock : ticks.length = d.error_.val) :
    ∃ out, run p cfg policy (.active (position a at_ s)) w (i :: j :: (ticks ++ [last])) =
        .ok (.returned (.returned true out) a.held a.banks,w) ∧
      out[root]? = some cell ∧ Published out outputs bytes := by
  have zero : Scheduler.step p cfg policy i w (.active (position a at_ s)) =
      .ok (.active (position a d.other s),w) := branch d.zero hit
  have four : Scheduler.step p cfg policy j w (.active (position a d.other s)) =
      .ok (.active (position a d.failure s),w) := branch d.four hit
  obtain ⟨out,run_,writes⟩ := d.error_.property.returns (p := p) (cfg := cfg) (policy := policy) (w := w)
    (tick := last) (seeded size) clock empty
  refine ⟨out,?_,written writes root_⟩
  simp only [run,zero,four,bind,Except.bind]
  exact run_

end Vive.Compiler.Correspondence.Tasks.Observe
