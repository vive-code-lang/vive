-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Full.Local
import Vive.Core.Reference.Interleaving.Bridge.Arms

/-! A callee without local slots needs no new private bank names.
    Each caller's actual bank rows and grant partition therefore
    suffice to fix the entire next task. -/
namespace ViveProofs.Concurrency.Interference.Full
open Vive.Core Reference
open Scheduler (Activation)
open Confluence (thread)

private theorem call {a : Activation}
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name types xs []) y n))
    (found : Machine.findProc p name = .ok q) (empty : q.decl.locals = []) : Free (Scheduler.active p cfg policy) a := by
  intro w u z ran other
  simp [Scheduler.active,Interleaving.hit site,Scheduler.advanceFrame,Machine.advance,site,prepare_empty,found,bind,Except.bind,
    pure,Except.pure] at ran ⊢
  cases h : q.decl.nativeLeaf.isSome <;> simp only [h,Bool.false_eq_true,if_false,if_true] at ran ⊢
  · simp [Machine.frame,empty,Scheduler.privateBanks] at ran ⊢
    cases h : Scheduler.partition (Capabilities.callCut a.frame.proc a.frame.pc q.decl) a.held <;> simp only [h] at ran ⊢
    · contradiction
    rename_i pair
    obtain ⟨_,_⟩ := pair
    cases ran
    rfl
  · contradiction

abbrev isolated := Vive.Core.Reference.Interleaving.Bridge.Arms.isolated

theorem isolated.free {a : Activation} (ok : accepts (thread a) (fun _ => isolated p)) : Free (Scheduler.active p cfg policy) a := by
  cases pc : a.frame.proc.code[a.frame.pc]? <;> simp only [accepts,thread,pc,Option.any] at ok
  · contradiction
  unfold isolated Vive.Core.Reference.Interleaving.Bridge.Arms.isolated at ok
  split at ok
  · rename_i name _ _ _ _
    cases found : Machine.findProc p name <;> simp only [found,Except.toOption,Option.any] at ok
    · contradiction
    exact call pc found (List.isEmpty_iff.mp ok)
  · apply Full.free
    simpa [accepts,thread,pc] using ok

end ViveProofs.Concurrency.Interference.Full
