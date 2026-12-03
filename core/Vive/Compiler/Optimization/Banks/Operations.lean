-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Rows
import Vive.Core.Reference.BankLifetime.Direct

/-! Execution of the two bank instructions in the actual scheduler.
A restore observes the saved word even if it writes its own bank slot. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
variable {a : Activation} {p : Checked} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {w : World}
variable {i d y n : Nat} {x : Arg}
open BankLifetime (continued)
open Interleaving (hit)

def pushState (a : Activation) (pc i : Nat) (v : UInt64) :=
  continued a pc a.frame.slots (afterSave a.frame.slots a.banks i v)

def popState (a : Activation) (y n i d : Nat) (k : Identity) :=
  match k.saved with
  | [] => continued a n a.frame.slots (physical a.frame.slots a.banks).toArray
  | v :: _ => continued a y (a.frame.slots.set! d (some (.word v))) (restored a.frame.slots a.banks d i v)

theorem saved (site : a.frame.proc.code[a.frame.pc]? = some (.step (.bank (.save i x)) y n))
    (inside : i < a.banks.size) (width : a.frame.slots.size = a.banks.size) :
    (Scheduler.active p cfg policy a w).toOption =
      (readArg a.frame.slots x).toOption.map (fun v => (.active (pushState a y i v),w)) := by
  simp only [Scheduler.active,hit site,runBank,IR.BankOp.model,save inside width]
  cases (readArg a.frame.slots x).toOption <;> simp [pushState,continued,pure,Except.pure,bind,Except.bind,throw,Except.toOption]

theorem popped (site : a.frame.proc.code[a.frame.pc]? = some (.step (.bank (.restore d i)) y n))
    (index : (keys a.banks)[i]? = some k) (inside : d < a.banks.size) :
    Scheduler.active p cfg policy a w = .ok (.active (popState a y n i d k),w) := by
  simp only [Scheduler.active,hit site,runBank,IR.BankOp.model,restore index]
  cases stack : k.saved with
  | nil => simp [popState,stack,continued,pure,Except.pure,bind,Except.bind]
  | cons v tail =>
    obtain ⟨r,found,val⟩ := restored_value (s := a.frame.slots) (i := i) (v := v) inside
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,found,val,popState,stack,continued,pure,Except.pure,bind,Except.bind]

theorem key_push (at_ : (keys ls)[i]? = some k) : (keys (afterSave s ls i v))[i]? = some (push v k) := by
  simp only [saved_keys,List.getElem?_modify_eq,at_]
  rfl

private theorem keys_popped {ks : List Identity} : ((ks.modify i (push v)).modify i pop) = ks := by
  induction ks generalizing i with
  | nil => simp
  | cons h t ih =>
    cases i
    · rfl
    · exact congrArg (h :: ·) (ih (i := _))

theorem pair_keys : keys (restored s (afterSave s ls i v) d i v) = keys ls := by
  rw [restored_keys,saved_keys,keys_popped]

theorem keys_size (h : keys a₁ = keys a₂) : a₁.size = a₂.size := by
  simpa using congrArg List.length h

@[simp] theorem push_width : (afterSave s ls i v).size = ls.size := by
  simp [afterSave,physical]

@[simp] theorem pop_width : (restored s ls d i v).size = ls.size := by
  simp [restored,System.putWord,physical]

theorem pop_keys : keys (physical s ls).toArray = keys ls := by
  simp only [keys,Array.toArray_toList]
  exact keys_physical _ _

end Vive.Compiler.Optimization.Banks
