-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Install
import Vive.Core.Reference.BankLifetime.Cleanup
import Vive.Core.Reference.Interleaving.Protocol

namespace Vive.Core.Reference.BankLifetime
open Scheduler (Activation World Task)
open Interleaving (hit)

variable {a b : Activation} {op : IR.Bank}

def bank (d : Proc) (width : Nat) : IR.Bank → Bool
  | .cleanup => decide (Cleans d width)
  | _ => true

theorem bank_effect (law : bank a.frame.proc.decl a.banks.size op)
    (ran : Scheduler.runBank cfg a w op y n = .ok (.active b,z)) :
    b.banks.size = a.banks.size ∧ Fixed a.frame.slots a.banks b.frame.slots b.banks := by
  have simple (k : Payload op) :=
    And.intro (k.rebuilt ran).width ((k.rebuilt ran).fixed (k.refresh ran).retains)
  cases op with
  | save => exact simple .save
  | copy => exact simple .copy
  | views => exact simple .views
  | restore => exact restoredSlots ran
  | cleanup => exact cleanedSlots (of_decide_eq_true law) ran

private theorem step_bank (law : bank a.frame.proc.decl a.banks.size op)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.bank op) y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) : Advances a w y n t z := by
  simp only [Scheduler.active,hit site] at ran
  cases Interleaving.Hosted.bank_step ran with
  | advance _ _ _ =>
    obtain ⟨width,flow⟩ := bank_effect law ran
    exact .next (branch _) rfl rfl rfl width rfl flow.evolution

private theorem step_protocol (site : a.frame.proc.code[a.frame.pc]? = some (.step (.protocol service) y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) : Advances a w y n t z := by
  simp only [Scheduler.active,hit site] at ran
  cases Interleaving.Hosted.protocol_step ran with
  | wait => exact .wait
  | advance observed =>
    refine .next (branch _) rfl rfl rfl rfl rfl ?_
    cases observed <;> first | exact .same _ _ | exact (Retains.set (by simp [Grows])).evolution

/-- Local instructions whose direct array-owner provenance is determined
    from the operation and slot destinations. -/
def direct (d : Proc) (width : Nat) : Op → Bool
  | .alloc .. | .fromWords .. | .drop .. | .reserve .. | .protocol .. | .choice => true
  | .move i j => i < width && j < width
  | .bank op => bank d width op
  | act => ordinary act

theorem step_direct (ok : direct a.frame.proc.decl a.banks.size act)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step act y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) : Advances a w y n t z := by
  unfold direct at ok
  split at ok
  · exact step_issue .alloc site ran
  · exact step_issue .words site ran
  · exact step_drop site ran
  · exact step_reserve site ran
  · exact step_protocol site ran
  · simp [Scheduler.active,hit site,pure,Except.pure] at ran
    obtain ⟨rfl,rfl⟩ := ran
    exact .stays cfg.branch rfl
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact step_move site ok.1 ok.2 ran
  · exact step_bank ok site ran
  · exact step_plain ok site ran

end Vive.Core.Reference.BankLifetime
