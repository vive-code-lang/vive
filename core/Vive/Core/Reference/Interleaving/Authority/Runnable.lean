-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Protocol
import Vive.Core.Reference.Interleaving.Authority.Control
import Vive.Core.Reference.Interleaving.Runnable.Grants

/-! Grant-side readiness for the scheduler's actual partition, merge
    and protocol calls. Data-side progress supplies any register operand. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

variable {id : Nat} {p : Checked} {plan : Plan p} {root : CheckedProc}

private theorem Stack.canReturn (stack : Stack plan id g base root d q ks ss cursor)
    (parent : ks ≠ []) (valid : (model id).world g) (end_ : Held id d (Typing.exits q.decl ok) x g cursor) :
    ∃ k rest, ss = k::rest ∧ (Scheduler.rejoin k.cut x k.held).isOk := by
  cases stack with
  | root => contradiction
  | call member _ family parked resume =>
    obtain ⟨_,joined,_⟩ := resume.rejoin end_ parked family valid member false
    exact ⟨_,_,rfl,by rw [joined]; rfl⟩

private theorem Join.canJoin (join : Join plan q lp rp k s) (member : q ∈ p.procs)
    (valid : (model id).world g) (family : (model id).family k d l r)
    (left : Ready plan id g l lp lt cursor) (right : Ready plan id g r rp rt cursor) :
    Runnable.Joins k lt rt := by
  unfold Runnable.Joins
  split
  · rename_i hl hr
    cases hl
    cases hr
    obtain ⟨_,merged,_⟩ := join.rejoin left right family valid member
    rw [merged]; rfl
  · trivial

theorem Ready.runnable {w : World} (task : Ready plan id w.protocols d q t cursor) (ok : (model id).world w.protocols) :
    Runnable.Grants p cfg t w := by
  induction task with
  | active stack point =>
    constructor
    · intro _ _ _ _ _ _ _ _ _ site _ found _
      obtain ⟨_,_,_,_,_,split,_⟩ := point.call ok site (find_proc found)
      rw [split]; rfl
    · intro _ _ _ site left right
      obtain ⟨_,_,_,_,split,_⟩ := point.fork ok site (find_proc left) (find_proc right)
      rw [split]; rfl
    · intro b site parent
      exact stack.canReturn parent ok (point.returns site)
    · intro op y n site supplied
      obtain ⟨_,held,_,allow,_⟩ := point.read site
      exact (protocol_progress allow held ok).mpr supplied
  | done | fault => trivial
  | joining member _ family join left right il ir =>
    exact ⟨il, ir, join.canJoin member ok family left right⟩

end Vive.Core.Reference.Interleaving.Authority
