-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Tree

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open Interleaving
open Scheduler (Task Activation)
open Machine

variable {c : Arena.Certificate src p entry}

structure Effect (p : Checked) (q : CheckedProc) (exterior : Counts) (tags : Tags)
    (m : Memory) (task next : Task) (n : Memory) : Prop where
  tree : Tree p q next exterior
  change : Change tags m n (holdings p q task) (holdings p q next) exterior

theorem Certificate.action (law : Certificate c) (act : Hosted.Action p policy m task next n)
    (forest : Forest c policy q args task) (valid : Reserved p q task exterior tags m) (world : Valid p.records tags m) :
    Effect p q exterior tags m task next n := by
  obtain ⟨ledger,tree⟩ := valid
  cases act with
  | same | denied => exact ⟨tree,.keep ledger ⟨rfl,rfl⟩ rfl⟩
  | advance raw | stop raw =>
    cases forest with | active here =>
      obtain ⟨stack,counts⟩ := law.machine here ledger world tree raw
      exact ⟨stack,counts⟩
  | scheduled site action update _ =>
    cases forest with | active here =>
      obtain ⟨_,_,_,rule⟩ := law.operation here site
      have eq := scheduled action rule
      have kept : Unchanged m n := by
        cases update with
        | same => exact ⟨rfl,rfl⟩
        | cleanup h => exact unchanged_cleanup h
      exact ⟨tree,.keep ledger kept (by simp only [holdings,worker,eq])⟩
  | @launch gate lp rp a _ _ _ _ _ site lf rf =>
    cases forest with | active here =>
      obtain ⟨l,r,_,_,seen,lc,rc⟩ := law.fork here site lf rf
      obtain ⟨_,frame_,_⟩ := here.now
      obtain ⟨left,right⟩ := frame_.workers site lf rf
      have ls := (law.locals ⟨left.proc,by simpa using left.body⟩).entry left.valid
      have rs := (law.locals ⟨right.proc,by simpa using right.body⟩).entry right.valid
      have lc_ := closedOver seen lc.1
      have rc_ := closedOver seen rc.1
      have both := launch l r lc_ rc_ ls rs
      refine ⟨?_,.keep ledger ⟨rfl,rfl⟩ ?_⟩
      · have captureL := l.entered lc_ (prepare_empty _ _) ls
        have captureR := r.entered rc_ (prepare_empty _ _) rs
        have takeL := splitLeft both captureL
        rw [plus_swap] at both
        have takeR := splitLeft both captureR
        simp only [holdings,worker,plus_assoc] at ledger
        have outer := Stack.backed tree
        have validL := lc.exterior seen l (prepare_empty _ _) ls ledger outer
        have validR := rc.exterior seen r (prepare_empty _ _) rs ledger outer
        rw [takeL,plus_assoc] at validL
        rw [takeR,plus_assoc] at validR
        simp only [Tree,holdings,target_eq lf,target_eq rf,worker,pile,plus_nothing,Machine.frame,suspend,plus_assoc]
        exact ⟨tree,validL,validR⟩
      · simp only [holdings,target_eq lf,target_eq rf,worker,suspend,Machine.frame,pile,plus_nothing,both,plus_assoc]
  | joined =>
    cases forest with | joining here site lf rf left right =>
    cases left with | done ls le _ =>
    cases right with | done rs re _ =>
      obtain ⟨l,r,_⟩ := law.fork here site lf rf
      have lEmpty := (law.locals ⟨ls.proc,by simpa using ls.body⟩).exit le.2
      have rEmpty := (law.locals ⟨rs.proc,by simpa using rs.body⟩).exit re.2
      refine ⟨tree.1,.keep ledger ⟨rfl,rfl⟩ ?_⟩
      simp only [holdings,target_eq lf,target_eq rf,worker,suspend,plus_assoc] at ledger
      have join := joined l r lEmpty rEmpty (here.now.typed here.start.valid).1.1 ledger
      simp only [holdings,target_eq lf,target_eq rf,worker,suspend,join,plus_assoc]

private theorem Change.partner (h : Change tags m n f g (plus sibling outside))
    (old : Ledger tags m (plus f (plus sibling outside))) : Shift (plus f outside) (plus g outside) sibling := by
  have shift := h.shift old
  rw [plus_comm sibling outside] at shift
  exact shift.extend

private theorem Change.under (h : Change tags m n f g (plus sibling (plus parked outside))) :
    Change tags m n (plus f (plus sibling parked)) (plus g (plus sibling parked)) outside := by
  rw [←plus_assoc sibling] at h
  exact h.extend

private theorem Change.underRight (h : Change tags m n f g (plus sibling (plus parked outside))) :
    Change tags m n (plus sibling (plus f parked)) (plus sibling (plus g parked)) outside := by
  rw [plus_swap sibling f, plus_swap sibling g]
  exact h.under

theorem Certificate.event (law : Certificate c) (action : Hosted.Event driver p cfg policy t w host u v next)
    (forest : Forest c policy q args t) (valid : Reserved p q t outside tags w.memory)
    (store : Valid p.records tags w.memory) : Effect p q outside tags w.memory t u v.memory := by
  induction action generalizing q args outside with
  | ordinary _ act => exact law.action act forest valid store
  | wait => exact ⟨valid.tree,.keep valid.ledger ⟨rfl,rfl⟩ rfl⟩
  | @call a _ out _ _ r receipt =>
    cases forest with | active here =>
      refine ⟨valid.tree,.keep valid.ledger (by rw [receipt.confined.frame]; exact ⟨rfl,rfl⟩) ?_⟩
      exact (law.providerHoldings here r.site r.found r.native out _).symm
  | left _ ih =>
    cases forest with | joining _ _ lf rf l r =>
      obtain ⟨ledger,tree⟩ := valid
      simp only [Tree,holdings,target_eq lf,target_eq rf,plus_assoc] at ledger tree
      obtain ⟨new,delta⟩ := ih l ⟨ledger,tree.2.1⟩ store
      refine ⟨?_,?_⟩
      · simp only [Tree,target_eq lf,target_eq rf]
        exact ⟨tree.1,new,tree.2.2.shift (delta.partner ledger)⟩
      · simp only [holdings,target_eq lf,target_eq rf]
        exact delta.under
  | right _ ih =>
    cases forest with | joining _ _ lf rf l r =>
      obtain ⟨ledger,tree⟩ := valid
      simp only [Tree,holdings,target_eq lf,target_eq rf,plus_assoc] at ledger tree
      rw [plus_swap] at ledger
      obtain ⟨new,delta⟩ := ih r ⟨ledger,tree.2.2⟩ store
      refine ⟨?_,?_⟩
      · simp only [Tree,target_eq lf,target_eq rf]
        exact ⟨tree.1,tree.2.1.shift (delta.partner ledger),new⟩
      · simp only [holdings,target_eq lf,target_eq rf]
        exact delta.underRight

end Vive.Core.Reference.Ownership.Arena.Scoped
