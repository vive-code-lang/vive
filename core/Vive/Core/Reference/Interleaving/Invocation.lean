-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Running
import Vive.Core.Reference.Interleaving.Host

/-! An external call with a resolved provider and prepared arguments
    reaches its driver exactly once. A suspended driver retains the
    activation. A reply restores the staged arguments and memory. -/
namespace Vive.Core.Reference.Interleaving.Hosted.Invocation
open Scheduler (Activation Task World)

abbrev Answer := Option Effect
abbrev Continue := Answer → Task × World

def applied (k : Continue) (r : Answer × σ) :=
  let (task,store) := k r.1
  (task,store,r.2)

def resume (a : Activation) (w : World) (args : List Nat) (parents : List (Nat × ByteView)) (y n : Nat) : Continue
  | none => (.active a,w)
  | some out => (.active {a with frame := Provider.resume a.frame args parents y n out},{w with memory := out.mem})

variable {a : Activation} {w : World}

theorem ordinary (ran : Scheduler.active p cfg policy a w = .ok (t,v)) :
    Hosted.advance d p cfg policy a (w,h) = .ok (t,v,h) := by
  unfold Hosted.advance Hosted.observe
  split <;> rename_i got
  · cases ran.symm.trans got; rfl
  · cases ran.symm.trans got

private theorem declines (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
    (prepared : prepareCall a.frame.slots xs ws = .ok (some (values,parents)))
    (found : Machine.findProc p name = .ok child) (native : child.decl.nativeLeaf = some leaf) :
    ∃ msg, Scheduler.active p cfg policy a w = .error msg := by
  simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,prepared,found,native,
    Option.isSome_some,if_true,bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl⟩

theorem advanced (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
    (prepared : prepareCall a.frame.slots xs ws = .ok (some (values,parents)))
    (found : Machine.findProc p name = .ok child) (native : child.decl.nativeLeaf = some leaf) :
    Hosted.advance d p cfg policy a (w,host) =
      (d child.decl values w.memory host).map (applied (resume a w xs parents y n)) := by
  obtain ⟨_,stopped⟩ := declines (cfg := cfg) (policy := policy) (w := w) site prepared found native
  unfold Hosted.advance Hosted.observe
  split
  · rename_i run; cases stopped.symm.trans run
  split
  · rename_i here
    cases site.symm.trans here
    split
    · rename_i pre target
      cases prepared.symm.trans pre
      cases found.symm.trans target
      split
      · split <;> rename_i response <;> simp only [response,Except.map,applied,resume]
      · rename_i empty; rw [empty] at native; contradiction
    · rename_i impossible; exact (impossible _ _ _ prepared found).elim
  · rename_i impossible; exact (impossible _ _ _ _ _ _ site).elim
theorem selected (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
    (prepared : prepareCall a.frame.slots xs ws = .ok (some (values,parents)))
    (found : Machine.findProc p name = .ok child) (native : child.decl.nativeLeaf = some leaf) :
    Hosted.select d p cfg policy admit a (w,host) =
      (d child.decl values w.memory host).map (applied (resume a w xs parents y n)) := by
  simp only [Hosted.select,site]
  exact advanced site prepared found native

end Vive.Core.Reference.Interleaving.Hosted.Invocation
