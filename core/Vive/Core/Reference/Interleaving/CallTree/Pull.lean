-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Observation

/-! Recover one more local instruction from the remaining tree.
    A child’s next observation is prepended to its own history
    and to the interleaving seen by the parent. -/
namespace Vive.Core.Reference.Interleaving.CallTree

open Machine (Frame Continuation)
open ParallelReturn (resumeCaller)
open Scheduler (Activation Task World)
open Vive.Memory (Interleave)
variable {d : Hosted.Driver σ} {o : Observe α}

private def Tail (o : Observe α) (d : Hosted.Driver σ) (p : Checked) (policy : RunPolicy) (log : List α)
    (tag : Bool) (slots : Slots) : Machine.Next → Prop
  | .next f ks _ => Pending o d p policy f ks log tag slots
  | .stop out _ => log = [] ∧ out = .returned tag slots

private theorem machine (step : InstructionStep p policy f ks m u) (tail : Tail o d p policy xs tag slots u) :
    Pending o d p policy f ks (o.frame policy f m ++ xs) tag slots := by
  cases step with
  | fault _ => cases tail.2
  | jump site =>
    simp only [Observe.frame,site]
    exact Pending.prepend tail (fun later => .jump site later)
  | ret site =>
    simp only [Observe.frame,site,List.nil_append]
    cases ks with
    | nil => obtain ⟨rfl,eq⟩ := tail; cases eq; exact Pending.context site .nil
    | cons _ _ =>
      obtain ⟨_,_,_,_,resumed,stack,rfl⟩ := tail
      exact Pending.context site (.next resumed stack)
  | op site raw =>
    simp only [Observe.frame,site,raw,Except.toOption,Option.elim_some]
    exact Pending.prepend tail (fun later => .op (hit site) (.value raw) later)
  | refused site no =>
    simp only [Observe.frame,site,runOp,throw,Except.toOption]
    exact Pending.prepend tail (fun later => .refused site no later)
  | call site prep found native =>
    rename_i name ts args ws y n actual parents callee
    have hit : Machine.findProc p name = .ok callee := by simp [Machine.findProc,Checked.findProc?_eq,found]
    simp only [Observe.frame,site,runOp,throw,Except.toOption]
    exact Pending.call site prep hit (by simpa using native) tail

private theorem quiet {a : Activation} (run : Machine.advance p policy a.frame a.stack m = .ok (.stop (.returned tag slots) n)) :
    o.frame policy a.frame m = [] := by
  generalize a.stack = ks at run
  cases ks <;> cases InstructionStep.observed run
  rename_i site
  simp [Observe.frame,site]

theorem Edge.before (step : Edge o d p policy t m h xs u n k) (future : Forest o d p policy u ys ok slots) :
    Forest o d p policy t (xs++ys) ok slots := by
  induction step generalizing ys ok slots with
  | same | waiting => exact future
  | local_ raw => exact .active (machine (InstructionStep.observed raw) future.start)
  | execute site act frame stack =>
    have tail := future.start
    rw [frame,stack] at tail
    exact .active (tail.prepend fun rest => .op site act rest)
  | stop raw =>
    cases future
    have h := machine (o := o) (d := d) (InstructionStep.observed raw) ⟨rfl,rfl⟩
    rw [quiet raw] at h
    exact .active h
  | answer site prep found native issued =>
    exact .active (future.start.prepend fun rest => .foreign site prep found native issued rest)
  | fork site left right =>
    cases future with
    | joining one two order tail =>
      exact .active (tail.prepend fun rest => .fork site left right one.start.root two.start.root order rest)
  | joined => exact .joining .done .done .nil future.start
  | faultLeft | faultRight => cases future
  | left _ ih =>
    cases future with
    | joining one two order tail =>
      rw [←List.append_assoc]
      exact .joining (ih one) two (interleave_left order _) tail
  | right _ ih =>
    cases future with
    | joining one two order tail =>
      rw [←List.append_assoc]
      exact .joining one (ih two) (interleave_right order _) tail

end Vive.Core.Reference.Interleaving.CallTree
