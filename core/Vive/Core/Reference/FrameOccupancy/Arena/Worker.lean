-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Frame
import Vive.Core.Reference.Interleaving.Holdings
import Vive.Core.Reference.Interleaving.HostStep

namespace Vive.Core.Reference.Ownership.Arena
open FrameOccupancy.Composition Machine
open Interleaving (suspend)
open Scheduler (Activation Task)

variable {c : Certificate src p entry} {f : Frame}

theorem FrameOK.typed (h : FrameOK c args f) (typed : Inputs p.records f.proc.decl args) :
    Interleaving.Hosted.Typed src p f := by
  obtain ⟨_,body,point⟩ := h
  obtain ⟨_,init,refine_⟩ := body.start
  have before := (Matches.initial typed
    (FrameOccupancy.entry f.proc args init typed.arity typed.present typed.bytes body.declared)).weaken refine_
  refine ⟨?_,_,body.flow,point.matched.realizes,_,point.matched⟩
  simpa [entrySlots,Proc.slots,typed.arity] using point.width.trans before.realizes.size_eq

theorem Saved.typed (h : Saved c root inputs q args ks) (typed : Inputs p.records root.decl inputs) :
    Inputs p.records q.decl args ∧ Interleaving.Hosted.Suspended src p ks := by
  induction h with
  | empty => exact ⟨typed,by simp [Interleaving.Hosted.Suspended]⟩
  | push _ here cap _ ih =>
    exact ⟨cap.typed, List.forall_mem_cons.mpr ⟨(here.typed ih.1).park _,ih.2⟩⟩

theorem Current.typed (live : Current c root inputs f ks) (typed : Inputs p.records root.decl inputs) :
    Interleaving.Hosted.Typed src p f ∧ Interleaving.Hosted.Suspended src p ks := by
  obtain ⟨_,here,saved⟩ := live
  obtain ⟨actual,parents⟩ := saved.typed typed
  exact ⟨here.typed actual,parents⟩

theorem FrameOK.denied (h : FrameOK c args f) (site : f.proc.code[f.pc]? = some (.step op y n))
    (eligible : Provider.canRefuse op) : FrameOK c args {f with pc := n} := by
  obtain ⟨rows,body,point⟩ := h
  have known := point.atSite body site
  unfold Rule at known
  split at known
  · rename_i eq; cases eq; contradiction
  cases known.1 with
  | call => contradiction
  | op computed _ refusal =>
    exact ⟨rows,body,point.extend (policy := {}) (.denied site (Provider.mayDeny eligible))
      (point.matched.weaken (refusal _ (denied_edge eligible computed))) rfl⟩

theorem FrameOK.scheduled (h : FrameOK c args f) (site : f.proc.code[f.pc]? = some (.step op y n))
    (effect : Provider.Observed f.proc.decl op f.slots ok slots) :
    FrameOK c args {f with pc := if ok then y else n,slots} ∧
    ∃ row, Matches p.records args row f.slots ∧ safeOp p.records row op := by
  obtain ⟨rows,body,point⟩ := h
  have known := point.atSite body site
  unfold Rule at known
  split at known
  · rename_i eq; cases eq; cases effect
  refine ⟨?_,_,point.matched,known.2⟩
  cases known.1 with
  | call => cases effect
  | op computed yes no =>
    have next := edge (scheduled_edge point.matched effect computed) yes no
    exact ⟨rows,body,point.extend (policy := {}) (.scheduled site effect) (by simpa only [apply_ite] using next) effect.size⟩

structure Began (c : Certificate src p entry) (q : CheckedProc) (s : Slots) : Prop where
  proc : Interleaving.Hosted.Registered p c.names q
  body : q.decl.nativeLeaf.isSome = false
  valid : Inputs p.records q.decl s

theorem Began.enter (begin : Began c q s) : Current c q s (frame q s) [] := by
  obtain ⟨_,inside,found⟩ := begin.proc
  exact ⟨_,c.enter inside found (by simpa using begin.body) begin.valid,.empty⟩

theorem FrameOK.workers (here : FrameOK c args f) (site : Parallel.site f.proc f.pc = .ok fork)
    (lf : findProc p fork.left.name = .ok l) (rf : findProc p fork.right.name = .ok r) :
    Began c l (Interleaving.gather f.slots fork.left) ∧ Began c r (Interleaving.gather f.slots fork.right) := by
  obtain ⟨rows,body,point⟩ := here
  have gate := (ParallelReturn.site_calls _ _ _ site).2.1
  have both := (body.site _ _ gate (point.matched.realizes.size_eq.trans point.width)).2
  simp only [dispatchable,site,Bool.and_eq_true] at both
  have worker {arm : Parallel.Arm} {child : CheckedProc} (lookup : findProc p arm.name = .ok child)
      (start : ready p c.names (factsAt p.records f.proc.decl rows f.pc) arm) :
      Began c child (Interleaving.gather f.slots arm) := by
    have hit := Interleaving.Hosted.found lookup
    simp only [ready,hit,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at start
    exact ⟨⟨_,start.1,hit⟩,by simpa using start.2.1,(point.matched.gathered _).inputs start.2.2⟩
  exact ⟨worker lf both.1,worker rf both.2⟩

private theorem Exit.replay {arm : Parallel.Arm} (h : Exit p q (Interleaving.gather s arm) ok out)
    (found : findProc p arm.name = .ok q) :
    Interleaving.Replays k (fun pc slots => FrameOK c args ⟨k,pc,slots⟩) arm s out ok := by
  intro _ _ _ _ slots site before same
  rw [←same] at h
  exact (before.called site found (prepare_empty _ _)).2.2 _ _ (.inl h.1) h.2

theorem Current.join {a : Activation} (here : Current c root inputs a.frame a.stack)
    (site : Parallel.site a.frame.proc a.frame.pc = .ok fork)
    (lf : findProc p fork.left.name = .ok lp) (rf : findProc p fork.right.name = .ok rp)
    (left : Exit p lp (Interleaving.gather a.frame.slots fork.left) l xs)
    (right : Exit p rp (Interleaving.gather a.frame.slots fork.right) r ys) :
    Current c root inputs (Interleaving.joined a fork l r xs ys banks).frame a.stack := by
  obtain ⟨_,now,saved⟩ := here
  refine ⟨_,?_,saved⟩
  exact Interleaving.replayJoin site (fun _ _ gate => (now.scheduled gate .gate).1)
    (left.replay lf) (right.replay rf)

end Vive.Core.Reference.Ownership.Arena
