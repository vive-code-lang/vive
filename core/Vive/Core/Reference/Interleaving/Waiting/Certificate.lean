-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting
import Vive.Core.Reference.Interleaving.Waiting.Network.Covered

/-! Certify the absence of simultaneous internal waits throughout
    the actual scheduled execution of a declaration. -/
namespace Vive.Core.Reference.Interleaving.Waiting
open Runnable (boot grants)
open Scheduler (World)

inductive Certificate (p : Checked) (q : CheckedProc) where
  | direct (all : p.procs.all nonblocking)
  | network (covered : Network.Covered p q)

def certify (p : Checked) (q : CheckedProc) : Result (Certificate p q) :=
  if free : p.procs.all nonblocking then .ok (.direct free)
  else Certificate.network <$> Network.certify p q

variable {p : Checked} {q : CheckedProc} {w : World}

/-- Successful prefixes of either interpreter may choose a different
    service configuration and allocation policy at each step. There
    is a nonwaiting protocol turn for every next configuration. -/
theorem Certificate.paths (c : Certificate p q) (auth : Authority.Plan p) (listed : q ∈ p.procs)
    (fresh : q.decl.capabilities.entry.model = (grants q).entry)
    (ran : Authority.Path p (boot q args mem).1 (boot q args mem).2 acts t w) :
    ¬ Deadlocked cfg w.protocols t := by
  obtain ⟨start,world⟩ := Authority.start auth q listed (grants q) fresh args mem 17
  have ready := (start.path world ran).1
  cases c with
  | direct all => exact fun stuck => never all ready (stuck 0)
  | network cover =>
    exact cover.enabled (cover.path (t := (boot q args mem).1) (w := (boot q args mem).2) cover.start start world ran) ready

theorem Certificate.hosted (c : Certificate p q) (ok : Runnable.Certificate src p q names)
    (ran : Hosted.run driver p cfg policy (boot q args mem).1 ((boot q args mem).2,h) ticks admit = .ok (t,w,after)) :
    ¬ Deadlocked next w.protocols t :=
  c.paths ok.authority ok.member ok.fresh (.hosted ran)

/-- With the data progress certificate, the actual scheduler completes
    a nonwaiting transition within the period of the reached tree. -/
theorem Certificate.scheduled (c : Certificate p q) (ok : Runnable.Certificate src p q names)
    (ready : Runnable.Progress p cfg policy q args mem Hosted.closed () (fun _ _ => true))
    (ran : Schedule.run p cfg policy (boot q args mem).1 (boot q args mem).2 ticks = .ok (t,w)) :
    ∀ start, Within p cfg policy t w start := by
  have can := classify ok ready ran
  split at can
  · exact (c.paths ok.authority ok.member ok.fresh (.stock ran) can.1).elim
  · exact can

end Vive.Core.Reference.Interleaving.Waiting
