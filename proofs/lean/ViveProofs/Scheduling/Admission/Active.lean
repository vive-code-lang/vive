-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Frame
import ViveProofs.Scheduling.Admission.Fork
import ViveProofs.Scheduling.Admission.Resources

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Scheduler (Activation)

namespace Mask
variable {a : Activation}

private theorem unmasked (ds : Mask) (other : gate a = false) : ds.unchanged a.frame := by
  unfold unchanged
  rw [code]
  split
  · unfold gate at other
    generalize a.frame.proc.code[a.frame.pc]? = ins at *
    cases ins with
    | none => rfl
    | some instr =>
      change some (suppress instr) = some instr
      unfold suppress
      split <;> first | rfl | contradiction
  · rfl

private theorem missing (off : gate a = false) (hit : a.frame.proc.code[a.frame.pc]! = .step .joinStart y n) :
    a.frame.proc.code[a.frame.pc]? = none := by
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at hit
  cases at_ : a.frame.proc.code[a.frame.pc]? <;> simp [at_] at hit
  · rfl
  · simp [gate,at_,hit] at off

theorem active (ds : Mask) (fits : ds.matchesVote policy a choice) :
    Scheduler.active (ds.graph p) cfg policy (ds.leaf a) w =
      (Scheduler.active p cfg (adjust policy a choice) a w).map ds.pair := by
  cases c : gate a
  · have same := ds.unmasked c
    simp only [adjust,c,Bool.false_and,Bool.false_eq_true,↓reduceIte,
      Scheduler.active,leaf,Relabel.leaf,Relabel.frame,relabel,fetched same]
    split
    · exact bank ds
    · exact protocol ds
    · rfl
    · have no := missing c (by assumption)
      have other := same.trans no
      simp only [declaration]
      split
      · rfl
      · simp only [Parallel.site,no,other,bind,Except.bind]
        rfl
    · exact advanceFrame ds same
  · obtain ⟨_,_,hit⟩ := instruction c
    exact ds.fork hit fits

end Mask

end ViveProofs.Scheduling.Admission
