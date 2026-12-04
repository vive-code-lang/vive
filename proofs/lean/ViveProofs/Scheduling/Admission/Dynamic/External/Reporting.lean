-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Waits
import ViveProofs.Scheduling.Admission.Dynamic.External.Delay

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

theorem Waits.report (h : Waits q s t) (bad : Reports q t msg) : Reports q s msg := by
  induction h with
  | start => exact bad
  | next _ wait ih => exact ih (.wait wait bad)

theorem Waits.append (h : Waits q s t) (more : Waits q t u) : Waits q s u := by
  induction more with
  | start => exact h
  | next _ w ih => exact ih.next w

theorem reports_iff : Reports q s msg ↔ ∃ t, Waits q s t ∧ q t = .error msg := by
  constructor
  · intro h
    induction h with
    | error err => exact ⟨_,.start,err⟩
    | wait one _ ih =>
      obtain ⟨t,more,err⟩ := ih
      exact ⟨t,(Waits.start.next one).append more,err⟩
  · rintro ⟨_,h,bad⟩
    exact h.report (.error bad)

end ViveProofs.Scheduling.Admission.Dynamic.External
