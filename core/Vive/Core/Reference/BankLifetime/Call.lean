-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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
  simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,pure_bind] at ran
  obtain ⟨_,enter,ran⟩ := Result.bind_ok ran
  obtain ⟨result,prepared,next⟩ := Result.bind_ok enter
  have edge := (h.code.edges site).1
  cases result with
  | none =>
    cases next
    have ws : ws.isEmpty = false := by simpa using Interleaving.refusedWindow prepared
    simp [ws,pure,Except.pure] at ran
    obtain ⟨rfl,rfl⟩ := ran
    exact ⟨.live (h.here rfl edge.2 rfl rfl rfl),.same _ _⟩
  | some pair =>
    obtain ⟨input,restored⟩ := pair
    obtain ⟨child,found,more⟩ := Result.bind_ok next
    split at more <;> try contradiction
    cases more
    simp only [List.length_cons,Nat.add_one_ne_self,beq_iff_eq,Bool.and_eq_true,and_false,if_false,pure_bind] at ran
    obtain ⟨⟨_,_⟩,_,ran⟩ := Result.bind_ok ran
    cases ran
    have code := all.found (Interleaving.Hosted.found found)
    have invoke := h.code.calls site
    have arity := invoke.arity found
    have allowed : Passable a.banks.size ids := by rw [h.size]; exact invoke.1
    constructor
    · apply Tree.live
      refine ⟨code,?_,fun h => h,.saved h.code h.size edge allowed.1 rfl ?_ h.stack⟩
      · simp [Machine.frame,Scheduler.privateBanks,Scheduler.gather_size,arity,Proc.slots]
      · simp [Machine.frame,Scheduler.privateBanks,Scheduler.gather_size]
    · have part := supplied (w := w) (hidden := []) (saved := moveArgs a.frame.slots ids) child allowed
        (by simp) (picked prepared) (prepare_size prepared) (by
          intro i out
          simp only [List.nil_append] at out
          rw [Ownership.move_at,if_neg out])
      simp only [←CallSlots.gather_eq,List.nil_append] at part
      exact (part.left (savedBanks a.stack a.saved)).trans Flow.assoc

end Linked

end Vive.Core.Reference.BankLifetime
