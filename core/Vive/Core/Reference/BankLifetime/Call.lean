-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallStep
import Vive.Core.Reference.BankLifetime.Code

namespace Vive.Core.Reference.BankLifetime
namespace Linked
open Scheduler (Activation)
open Table (Flow)
open Interleaving (hit)
variable {a : Activation} {rule : Classifier}

theorem Active.call (all : Covered p rule) (h : Active p need a rule)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts ids ws) y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) :
    Admitted p need t rule ∧ Transition (.active a) w t z := by
  have edge := (h.code.edges site).1
  simp only [Scheduler.active,hit site] at ran
  cases Interleaving.frame_call site ran with
  | refused _ => exact ⟨.live (h.here rfl edge.2 rfl rfl rfl),.same _ _⟩
  | @entered _ _ child _ _ prepared found _ _ =>
    have code := all.found (Interleaving.Hosted.found found)
    have invoke := h.code.calls site
    have arity := invoke.2.arity found
    have allowed : Passable a.banks.size ids := by rw [h.size]; exact invoke.passable
    constructor
    · apply Tree.live
      refine ⟨code,?_,fun h => h,.saved h.code h.size edge allowed.1 rfl ?_ h.stack⟩
      · simp [Machine.frame,Scheduler.privateBanks,arity,Proc.slots]
      · simp [Machine.frame,Scheduler.privateBanks]
    · have part := supplied (w := w) (hidden := []) (saved := moveArgs a.frame.slots ids) child allowed
        (by simp) (picked prepared) (prepare_size prepared) (by
          intro i out
          simp only [List.nil_append] at out
          rw [moveArgs_value,if_neg out])
      simp only [List.nil_append] at part
      exact (part.left (savedBanks a.stack a.saved)).trans Flow.assoc

end Linked

end Vive.Core.Reference.BankLifetime
