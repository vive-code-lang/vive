-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Protocol.Recording
import Vive.Std.Model

/-! Read the settlement request from a linked primitive. Commands
    from other libraries leave its history and phase unchanged. -/
namespace Vive.Interface.Settlement

def selected : Standard.Op → Standard.Event → Option Request
  | .inr (.inr op), e => request op e.2.2
  | _, _ => none

variable {id : Nat}

theorem selected_wait {ticket : Publish.Ticket bits}
    (wait : (Standard.runtime cap ticket).prim op x g e = some .wait) :
    selected op e = none := by
  rcases op with base | (pub | txn)
  · rfl
  · rfl
  obtain ⟨_,whole⟩ := Frame.wait (Link.wait_right (Link.wait_right wait))
  exact waiting whole

theorem Records.linked {ticket : Publish.Ticket bits}
    (fit : (Standard.model cap ticket id).rep d t x g)
    (initial : Records id c d.2.2 t.2.2 g.2.2)
    (permit : Standard.rules.prim op t = some arms)
    (branch : Language.pick arms b = some u)
    (ran : (Standard.runtime cap ticket).prim op x g e = some (.next b y h)) :
    Permits d.2.2 c (selected op e) ∧ Records id (c.advance (selected op e)) d.2.2 u.2.2 h.2.2 := by
  rcases op with base | (pub | txn)
  · obtain ⟨ty,raw⟩ := Link.untouched_right permit branch ran
    exact ⟨.silent,by simpa [selected,ty,raw]⟩
  · obtain ⟨_,grant,choice,step⟩ := Link.taken_right permit branch ran
    obtain ⟨ty,raw⟩ := Link.untouched_right grant choice step
    exact ⟨.silent,by simpa [selected,ty,raw]⟩
  · obtain ⟨_,grant,choice,step⟩ := Link.taken_right permit branch ran
    obtain ⟨_,grant,choice,step⟩ := Link.taken_right grant choice step
    exact initial.effect fit.2.2 grant choice step

end Vive.Interface.Settlement
