-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Running
import Vive.Core.Reference.Interleaving.SelectStep

/-! An external call with a resolved provider and prepared arguments
    reaches its driver exactly once. A suspended driver retains the
    activation. A reply restores the staged arguments and memory. -/
namespace Vive.Core.Reference.Interleaving.Hosted
namespace Invocation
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

/-- Only a call can fall back to a driver. -/
theorem unhandled (ran : Scheduler.active p cfg policy a w = .error e)
    (plain : ∀ name ts args ws y n, a.frame.proc.code[a.frame.pc]? ≠ some (.step (.call name ts args ws) y n)) :
    Hosted.advance d p cfg policy a (w,h) = .error e := by
  unfold Hosted.advance Hosted.observe
  split <;> rename_i actual
  · cases ran.symm.trans actual
  · cases Except.error.inj (actual.symm.trans ran)
    split
    · rename_i site
      exact (plain _ _ _ _ _ _ site).elim
    · rfl

private theorem declines (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
    (prepared : prepareCall a.frame.slots xs ws = .ok (some (values,parents)))
    (found : Machine.findProc p name = .ok child) (native : child.decl.nativeLeaf = some leaf) :
    ∃ msg, Scheduler.active p cfg policy a w = .error msg := by
  simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,prepared,found,native,
    Option.isSome_some,if_true,bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl⟩

/-- A call that fails on the value machine can reach the driver only
    when its arguments were prepared and its callee is a native leaf. -/
theorem dispatch (ran : Scheduler.active p cfg policy a w = .error e)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts args windows) yes no))
    (looked : Machine.findProc p name = .ok child) :
    Hosted.advance d p cfg policy a (w,h) =
      match prepareCall a.frame.slots args windows,child.decl.nativeLeaf with
      | .ok (some (values,parents)), some _ =>
        (d child.decl values w.memory h).map (applied (resume a w args parents yes no))
      | _,_ => .error e := by
  unfold Hosted.advance Hosted.observe
  dsimp only
  split
  · simp_all
  · rename_i why failure
    cases Except.error.inj (failure.symm.trans ran)
    split
    · rename_i found
      cases Option.some.inj (site.symm.trans found)
      split
      · rename_i slots parents other prepared resolved
        cases Except.ok.inj (looked.symm.trans resolved)
        split
        · split <;> simp_all only [Except.map,applied,resume]
        · simp_all only [Except.map]
      · rename_i denied
        split
        · rename_i prepared _
          exact (denied _ _ _ prepared looked).elim
        · rfl
    · rename_i absent
      exact (absent _ _ _ _ _ _ site).elim

theorem advanced (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
    (prepared : prepareCall a.frame.slots xs ws = .ok (some (values,parents)))
    (found : Machine.findProc p name = .ok child) (native : child.decl.nativeLeaf = some leaf) :
    Hosted.advance d p cfg policy a (w,host) =
      (d child.decl values w.memory host).map (applied (resume a w xs parents y n)) := by
  obtain ⟨_,stopped⟩ := declines (cfg := cfg) (policy := policy) (w := w) site prepared found native
  rw [dispatch stopped site found,prepared,native]

theorem selected (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
    (prepared : prepareCall a.frame.slots xs ws = .ok (some (values,parents)))
    (found : Machine.findProc p name = .ok child) (native : child.decl.nativeLeaf = some leaf) :
    Hosted.select d p cfg policy admit a (w,host) =
      (d child.decl values w.memory host).map (applied (resume a w xs parents y n)) := by
  simp only [Hosted.select,site]
  exact advanced site prepared found native

end Invocation

/-- Each provider receipt or wait represents the selected worker's
    actual next step, including the updated provider state. -/
theorem advance_iff :
    Hosted.advance d p cfg policy a (w,h) = .ok (t,v,k) ↔ Hosted.Activity d p cfg policy a w h t v k := by
  constructor
  · exact observed
  · intro event
    cases event with
    | ordinary ran => exact Invocation.ordinary ran
    | waiting site prep found native done | returned site prep found native done =>
      rw [Invocation.advanced site prep found native,done]
      rfl

/-- The admission vote and activity reconstruct the full selected turn. -/
theorem SelectStep.runs (step : SelectStep d p cfg policy admit a w h out) :
    select d p cfg policy admit a (w,h) = .ok out := by
  cases step with
  | refused site optional off => exact select_refused site optional off
  | advanced on event => rw [select_permitted on]; exact advance_iff.mpr event

end Vive.Core.Reference.Interleaving.Hosted
