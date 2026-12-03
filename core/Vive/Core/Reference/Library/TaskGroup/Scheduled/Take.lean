-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Work

/-! The decision at a lane’s critical section. Observing a set
    token or an empty queue skips reservation. The selected
    callback starts only after a successful claim and unlock. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Claim (Request)
open SharedCell (acquired restored)
open Dialogue (Env)
open Dialogue.Scheduled (call prior)
open Interleaving.Hosted (Driver)
variable {f : Dialogue.Method p dst} {d : Driver σ} {l : Lane.Linked prog p q} {id : Lane.Handles}
  {r : Request} {e : Env} (s : Pass l) (a : Answers l id d)

include s a

theorem Pass.take (queue : Prefix (acquired id.queue r.original) (e.values 1))
    (first : e.values 2 = id.args r.pool) (valid : Lane.Accepts (Lane.suitable l.method) r) :
    Phase l.method d id r (takeArgs id r 0) l.loop.bindings.take e := by
  intro log ok slots run
  rw [Lane.claiming queue first] at run ⊢
  rw [call l.claim.toMethod l.claim.ordinary] at run
  obtain ⟨rfl,ready,see⟩ := s.claim r run
  refine ⟨Lane.claimReply see,?_⟩
  cases ok
  · by_cases more : r.more
    · rw [if_pos more]
      exact s.unchanged a queue first (.refused more)
    · rw [if_neg more]
      exact s.unchanged a queue first (.empty (Bool.eq_false_iff.mpr more))
  · have more := ready rfl
    rw [if_pos more]
    exact s.picked a queue first see more (valid _ _ (r.selected more))

def initial (id : Lane.Handles) (pool : Nat) (policy : RunPolicy) := Env.initial (id.args pool) {} policy

theorem Pass.round :
    Follows d p policy l.loop.bindings.script (initial id pool policy) (Round l.method id policy pool) := by
  intro log ok slots run
  rw [call l.lock.toMethod l.lock.ordinary] at run
  obtain ⟨value,loaded,rfl,queue,rfl⟩ := lock l.lock s.methods.lock a.lock run
  obtain ⟨r,rfl,rfl,rfl,valid⟩ := (a.queue value loaded).within policy pool
  refine ⟨SharedCell.Edit.lockProfile queue,?_⟩
  intro log tag raw run
  rw [call l.check.toMethod l.check.ordinary] at run
  obtain ⟨w,rfl,token,rfl⟩ := checked a.published l.check s.methods.check run
  refine ⟨Lane.checkProfile token,?_⟩
  by_cases clear : w = 0
  · subst w; rw [if_pos (beq_self_eq_true _)]
    exact s.take a queue rfl valid
  · rw [if_neg (mt beq_iff_eq.mp clear)]
    exact s.unchanged a queue rfl (.cancelled clear)

end Vive.Core.Reference.Library.TaskGroup.Scheduled
