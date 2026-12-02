-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Machine

namespace Vive.Core.Reference.Ownership.Arena.Linear
open Interleaving
open Scheduler (Task Activation)
variable {c : Arena.Certificate src p entry}

/-- A suspended slot is physically empty when the callee owns its
    ticket. A finished worker still owns the tickets it will return. -/
def holdings (p : Checked) (root : CheckedProc) : Task → Counts
  | .active a => worker a.frame a.stack
  | .returned (.returned _ slots) .. => count root.decl slots
  | .returned (.fault _) .. => nothing
  | .joining a fork _ l r => plus (worker a.frame a.stack)
      (plus (holdings p ((p.findProc? fork.left.name).getD root) l)
        (holdings p ((p.findProc? fork.right.name).getD root) r))

theorem joining {fork : Parallel.Site} {a : Activation}
    (lf : Machine.findProc p fork.left.name = .ok l) (rf : Machine.findProc p fork.right.name = .ok r) :
    holdings p q (.joining a fork cut xs ys) = plus (worker a.frame a.stack) (plus (holdings p l xs) (holdings p r ys)) := by
  rw [holdings,Hosted.found lf,Hosted.found rf]; rfl

theorem Ledger.left {fork : Parallel.Site} {a : Activation}
    (h : Ledger stage m (plus (holdings p q (.joining a fork cut xs ys)) other))
    (lf : Machine.findProc p fork.left.name = .ok l) (rf : Machine.findProc p fork.right.name = .ok r) :
    Ledger stage m (plus (holdings p l xs) (plus (holdings p r ys) (plus (worker a.frame a.stack) other))) := by
  rw [joining lf rf] at h
  exact h.keep ⟨rfl,rfl⟩ (fun _ => by unfold plus; omega)

theorem Ledger.right {fork : Parallel.Site} {a : Activation}
    (h : Ledger stage m (plus (holdings p q (.joining a fork cut xs ys)) other))
    (lf : Machine.findProc p fork.left.name = .ok l) (rf : Machine.findProc p fork.right.name = .ok r) :
    Ledger stage m (plus (holdings p r ys) (plus (holdings p l xs) (plus (worker a.frame a.stack) other))) := by
  rw [joining lf rf] at h
  exact h.keep ⟨rfl,rfl⟩ (fun _ => by unfold plus; omega)

theorem Certificate.needs (law : Certificate c) (forest : Forest c policy q args task)
    (valid : Ledger stage m (plus (holdings p q task) other)) (alone : Alone law.issuers q.decl other) :
    Needs (fun _ => law.ty) m task := by
  induction forest generalizing other with
  | done => trivial
  | active here => exact law.required here valid alone
  | joining here site lf rf _ _ left right =>
    obtain ⟨_,_,l,r⟩ := law.fork (registered law here) site lf rf
    exact ⟨left (valid.left lf rf) (fun bad => (l bad).elim),right (valid.right lf rf) (fun bad => (r bad).elim)⟩

private theorem stayed (valid : Ledger stage m holdings_) (kept : Unchanged m n)
    (same : ∀ k, next (current stage) k = holdings_ (current stage) k) :
    Change names d stage n next := ⟨_,valid.keep kept same,fun _ => rfl⟩

theorem Certificate.action (law : Certificate c) (act : Hosted.Action p policy m task next n)
    (forest : Forest c policy q args task) (valid : Ledger stage m (plus (holdings p q task) other))
    (alone : Alone law.issuers q.decl other) :
    Change law.issuers q.decl stage n (plus (holdings p q next) other) := by
  cases act with
  | same | denied => exact ⟨_,valid,fun _ => rfl⟩
  | advance raw | stop raw =>
    cases forest with | active here => exact law.machine here valid alone raw
  | scheduled site effect update _ =>
    cases forest with | active here =>
      obtain ⟨_,_,_,rule⟩ := law.operation here site
      have eq := scheduled effect rule
      have kept : Unchanged m n := by
        cases update with
        | same => exact ⟨rfl,rfl⟩
        | cleanup h => exact unchanged_cleanup h
      exact stayed valid kept (fun _ => by simp only [holdings,worker,eq])
  | launch site lf rf =>
    cases forest with | active here =>
      obtain ⟨l,r,_⟩ := law.fork (registered law here) site lf rf
      obtain ⟨_,frame_,_⟩ := here.now
      obtain ⟨left,right⟩ := frame_.workers site lf rf
      have ls := (law.localSlots ⟨left.proc,by simpa using left.body⟩).entry left.valid
      have rs := (law.localSlots ⟨right.proc,by simpa using right.body⟩).entry right.valid
      have cut := launch l r ls rs
      rw [joining lf rf]
      apply stayed valid ⟨rfl,rfl⟩
      intro k
      simp only [holdings,worker,plus,suspend,pile,weight.nil,Machine.frame,cut]
      omega
  | joined =>
    cases forest with | joining here site lf rf left right =>
    cases left with | done ls le _ =>
    cases right with | done rs re _ =>
      obtain ⟨l,r,_⟩ := law.fork (registered law here) site lf rf
      have lEmpty := (law.localSlots ⟨ls.proc,by simpa using ls.body⟩).exit le.2
      have rEmpty := (law.localSlots ⟨rs.proc,by simpa using rs.body⟩).exit re.2
      have join := Linear.joined l r lEmpty rEmpty (here.now.typed here.start.valid).1.1
      rw [joining lf rf] at valid
      apply stayed valid ⟨rfl,rfl⟩
      intro k
      simp only [holdings,worker,plus,suspend,join]
      omega

private theorem received (law : Certificate c) {r : Hosted.Request p a}
    (receipt : Hosted.Receipt driver r m host out next) (now : Active c policy q args a) :
    Unchanged m out.mem ∧ worker (r.resume out).frame (r.resume out).stack = worker a.frame a.stack := by
  have hit := Hosted.found r.found
  have member := ((now.body law.control).1.calls r.site hit).1
  have absent := law.leaf _ ⟨_,member,hit⟩ (by simp [r.native])
  have route := law.route (registered law now) r.site hit
  have params : arguments r.callee.decl = [] := by simp [arguments,absent]
  have free : NoLocals r.callee.decl out.slots := by simp [NoLocals,absent]
  have placed_ := route.returned (now.now.typed now.start.valid).1.1 r.prepared free
  rw [route.parked params,free.zero params] at placed_
  exact ⟨by rw [receipt.confined.frame]; exact ⟨rfl,rfl⟩,by
    simp only [Hosted.Request.resume,Provider.resume,worker,placed_]
    rfl⟩

theorem Certificate.event (law : Certificate c) (step : Hosted.Event driver p cfg policy task w host next v final)
    (forest : Forest c policy q args task) (valid : Ledger stage w.memory (plus (holdings p q task) other))
    (alone : Alone law.issuers q.decl other) :
    Change law.issuers q.decl stage v.memory (plus (holdings p q next) other) := by
  induction step generalizing q args other with
  | ordinary _ action => exact law.action action forest valid alone
  | wait => exact ⟨_,valid,fun _ => rfl⟩
  | call receipt =>
    cases forest with | active here =>
      obtain ⟨same,back⟩ := received law receipt here
      exact stayed valid same (by intro k; simp only [holdings,back])
  | left _ ih =>
    cases forest with | joining here site lf rf l r =>
      have child := (law.fork (registered law here) site lf rf).2.2.1
      obtain ⟨next,after,stable⟩ := ih l (valid.left lf rf) (fun fail => (child fail).elim)
      refine ⟨next,?_,fun _ => stable child⟩
      rw [joining lf rf]
      exact after.keep ⟨rfl,rfl⟩ (fun _ => by unfold plus; omega)
  | right _ ih =>
    cases forest with | joining here site lf rf l r =>
      have child := (law.fork (registered law here) site lf rf).2.2.2
      obtain ⟨next,after,stable⟩ := ih r (valid.right lf rf) (fun fail => (child fail).elim)
      refine ⟨next,?_,fun _ => stable child⟩
      rw [joining lf rf]
      exact after.keep ⟨rfl,rfl⟩ (fun _ => by unfold plus; omega)

end Vive.Core.Reference.Ownership.Arena.Linear
