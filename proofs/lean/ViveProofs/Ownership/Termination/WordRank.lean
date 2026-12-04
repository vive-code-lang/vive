-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.WordActions

/-!
# Inferring a guarded counter rank for a raw supplier

Compare and update operations name candidate counters. A
decreasing loop uses the current value as a rank, and an
increasing loop uses its distance from 2^64. A positive
initializer lets the checker prove strict growth for a
guarded doubling loop whose zero state would repeat.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination (Names)

namespace WordBounds

def counter (g : Checked) (q : CheckedProc) (slot : Nat) (grows : Bool) : Domain g q where
  State := State
  rank s := distance grows (get slot s)
  start := .steady 0 width
  holds a n s := a.invariant grows n (get slot s)
  init _ := ⟨rfl,Nat.zero_le _,Nat.le_of_lt (size _)⟩
  next i a := (flow (g := g) q slot i).options.map (fun (j,u) => (j,a.adjust grows u))
  step := by
    intro i j a s n t here turn
    obtain ⟨u,mem,ok⟩ := (flow q slot i).valid turn
    exact ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,State.updated here ok⟩
  done a := decide (a = .strict)
  less := by intro a _ _ ok h; cases of_decide_eq_true ok; exact h

theorem lower (s : Slots) (fit : (counter g q slot true).rank s < width) :
    (counter g q slot true).holds (State.steady 1 width) ((counter g q slot true).rank s) s := by
  change width-get slot s < width at fit
  have lt : get slot s < width := size _
  exact ⟨rfl,by omega,Nat.le_of_lt lt⟩

def fromPositive (names : Names (Quiet g)) (seen : Cache g q) (site : q.code[pc]? = some (.step (.set slot (.lit v)) y n))
    (pos : 0 < v.toNat) : Option (PLift (Stable g q pc)) := do
  let d := counter g q slot true
  let ⟨entry⟩ ← headBelow names seen y d (State.steady 1 width) width lower
  let ⟨children⟩ ← (called names q pc).toOption
  return ⟨by
    intro s
    apply stops children
    intro j t step
    obtain ⟨rfl,live⟩ := initiated step site pos
    apply entry
    change width - get slot t < width
    have limit : get slot t < width := size _
    omega⟩

def moving : Instr → Option (Nat × Bool)
  | .step (.bin .add i (.reg j) _) .. => if i = j then some (i,true) else none
  | .step (.bin .sub i (.reg j) (.lit _)) .. => if i = j then some (i,false) else none
  | _ => none

def propose (names : Names (Quiet g)) (q : CheckedProc) : Proposer g q :=
  let registers := (q.code.toList.filterMap moving).eraseDups
  fun seen pc =>
    match site : (q.code[pc]? : Option Instr) with
    | some (.step (.cmp _ (.reg slot) _) ..) =>
      registers.findSome? fun (i,grows) => if i = slot then head names seen pc (counter g q i grows) else none
    | some (.step (.set slot (.lit v)) ..) =>
      if registers.contains (slot,true) then
        if pos : 0 < v.toNat then fromPositive names seen site pos else none
      else none
    | _ => none

end WordBounds

end ViveProofs.Ownership.Termination
