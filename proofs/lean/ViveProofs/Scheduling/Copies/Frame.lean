-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Relabel.Frame
import ViveProofs.Scheduling.Copies.Machine

namespace ViveProofs.Scheduling.Copies
open Vive.Core Reference
open Relabel

namespace Projection
variable (b : Projection copies original) {a : Scheduler.Activation}

private theorem refused (get : Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! = some (i,n,issue))
    (blocked : Scheduler.allocationDenied cfg a i issue = true) :
    Scheduler.advanceFrame p cfg policy a w = .ok (.active {a with frame := {a.frame with pc := n}},w) := by
  dsimp only [Scheduler.advanceFrame]
  rw [get]
  dsimp only
  rw [if_pos blocked]
  rfl

theorem advanceFrame (loc : a.frame.proc ∈ copies.procs)
    (run : Scheduler.advanceFrame copies cfg policy a w = .ok out) :
    Scheduler.advanceFrame original cfg policy (b.leaf a) w = .ok (b.pair out) := by
  have site := b.fetched (pc := a.frame.pc) loc
  obtain ⟨t,v⟩ := out
  cases v
  cases Scheduler.frame_step run with
  | @denied i n issue get blocked =>
    have target : Scheduler.allocation? (b.proc a.frame.proc).decl (b.proc a.frame.proc).code[a.frame.pc]! =
        some (i,n,issue) := by rw [site,b.toRelabel.allocation,get]
    rw [Except.ok.inj (run.symm.trans (refused get blocked))]
    exact refused (a := b.leaf a) target blocked
  | stop step | next step =>
    have paired : Machine.advance original policy (b.frame a.frame) (b.stack a.stack) w.memory =
        (Machine.advance copies policy a.frame a.stack w.memory).map b.next := by
      rw [step,b.machine loc step]
      rfl
    rw [b.toRelabel.advanceFrame site paired,run]
    rfl

end Projection
end ViveProofs.Scheduling.Copies
