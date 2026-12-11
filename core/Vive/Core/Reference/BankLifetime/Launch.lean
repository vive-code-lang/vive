-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Launch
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
  cases Interleaving.launch_step (hit site) ran with
  | denied _ =>
    exact ⟨.live (h.here rfl (h.code.edges site).1.2 rfl rfl rfl),.same _ _⟩
  | @started fork q u _ _ _ plan qAt uAt _ =>
    have schema := h.code.workers plan
    have ls := schema.left.2.arity qAt
    have rs := schema.right.2.arity uAt
    have l := all.found (Interleaving.Hosted.found qAt)
    have r := all.found (Interleaving.Hosted.found uAt)
    constructor
    · refine .fork (h.here rfl (Array.getElem?_eq_some_iff.mp site).1 rfl rfl rfl) schema.exit
        (.live ⟨l,?_,fun h => h,.root ?_⟩) (.live ⟨r,?_,fun h => h,.root ?_⟩) <;>
        simp [Machine.frame,Scheduler.privateBanks,Interleaving.gather,Proc.slots,ls,rs]
    · have allowed : Passable a.banks.size fork.left.slots := by rw [h.size]; exact schema.left.passable
      have next : Passable a.banks.size fork.right.slots := by rw [h.size]; exact schema.right.passable
      exact forked (s := a.frame.slots) (tail := savedBanks a.stack a.saved) w q u allowed next fork.separate

end Linked

end Vive.Core.Reference.BankLifetime
