-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Code
import Vive.Core.Reference.BankLifetime.Forking

namespace Vive.Core.Reference.BankLifetime
namespace Linked
open Scheduler (Activation)
open Interleaving (hit)
variable {a : Activation} {rule : Classifier}

theorem Active.launch (all : Covered p rule) (h : Active p need a rule) (site : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) :
    Admitted p need t rule ∧ Transition (.active a) w t z := by
  simp only [Scheduler.active,hit site] at ran
  split at ran
  · cases ran
    exact ⟨.live (h.here rfl (h.code.edges site).1.2 rfl rfl rfl),.same _ _⟩
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  obtain ⟨fork,plan,ran⟩ := Result.bind_ok ran
  obtain ⟨_,left,ran⟩ := Result.bind_ok ran
  obtain ⟨_,right,ran⟩ := Result.bind_ok ran
  obtain ⟨q,qAt,done⟩ := Result.bind_ok left
  obtain ⟨u,uAt,built⟩ := Result.bind_ok right
  cases done
  cases built
  obtain ⟨⟨_,_⟩,_,ran⟩ := Result.bind_ok ran
  cases ran
  have schema := h.code.workers plan
  have ls := schema.left.arity qAt
  have rs := schema.right.arity uAt
  have l := all.found (Interleaving.Hosted.found qAt)
  have r := all.found (Interleaving.Hosted.found uAt)
  constructor
  · refine .fork (h.here rfl (Array.getElem?_eq_some_iff.mp site).1 rfl rfl rfl) schema.exit
      (.live ⟨l,?_,fun h => h,.root ?_⟩) (.live ⟨r,?_,fun h => h,.root ?_⟩) <;>
      simp [Machine.frame,Scheduler.privateBanks,Scheduler.gather_size,Proc.slots,ls,rs]
  · have allowed : Passable a.banks.size fork.left.slots := by rw [h.size];exact schema.left.1
    have next : Passable a.banks.size fork.right.slots := by rw [h.size];exact schema.right.1
    have flow := forked (s := a.frame.slots) (tail := savedBanks a.stack a.saved) w q u allowed next fork.separate
    simp only [←CallSlots.gather_eq] at flow
    exact flow

end Linked

end Vive.Core.Reference.BankLifetime
