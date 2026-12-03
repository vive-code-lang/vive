-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Work
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Problem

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
  {r : Request} {e : Env} (s : Pass l) (a : Publication p d)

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
      exact s.unchanged a queue first valid (.refused more)
    · rw [if_neg more]
      exact s.unchanged a queue first valid (.empty (Bool.eq_false_iff.mpr more))
  · have more := ready rfl
    rw [if_pos more]
    exact s.picked a queue first see more valid

def initial (id : Lane.Handles) (pool : Nat) (policy : RunPolicy) := Env.initial (id.args pool) {} policy

open Dialogue.Scheduled (Needs Exception calls)
open SharedCell (handle)
variable {except : Exception Mark}

private theorem check_ (queue : Prefix (acquired id.queue r.original) slots)
    (valid : Lane.Accepts (Lane.suitable l.method) r) :
    Follows d p r.policy (.call l.loop.bindings.check #[Dialogue.itemAt 1 2] Lane.check l.loop.bindings.take
      (l.loop.bindings.stop 1)) ((initial id r.pool r.policy).bind slots {})
        (prior (Round l.method id r.policy r.pool) [.acquired id.queue r.original]) := by
  intro log tag raw run
  rw [call l.check.toMethod l.check.ordinary] at run
  obtain ⟨w,rfl,token,rfl⟩ := checked a l.check s.methods.check run
  refine ⟨Lane.checkProfile token,?_⟩
  by_cases clear : w = 0
  · subst w; rw [if_pos (beq_self_eq_true _)]
    exact s.take a queue rfl valid
  · rw [if_neg (mt beq_iff_eq.mp clear)]
    exact s.unchanged a queue rfl valid (.cancelled clear)


private theorem start
    (read_ : ∀ log tag slots, run d p policy l.lock.proc #[some (handle id.queue),none,none] log tag slots →
      except.result log (∃ v, Valid l.method v ∧ tag = true ∧ Prefix (acquired id.queue v) slots ∧ log = [.acquired id.queue v])) :
    Needs (calls observe d p policy) (.of l.loop.bindings.script) (initial id pool policy) (Round l.method id policy pool) except := by
  intro log ok slots run_
  rw [call l.lock.toMethod l.lock.ordinary] at run_
  apply Exception.map (read_ _ _ _ run_)
  rintro ⟨value,good,rfl,queue,rfl⟩
  obtain ⟨r,rfl,rfl,rfl,valid⟩ := good.within policy pool
  exact ⟨SharedCell.Edit.lockProfile queue,Needs.allow (check_ s a queue valid)⟩

theorem Pass.leading :
    Needs (calls observe d p policy) (.of l.loop.bindings.script) (initial id pool policy)
      (Round l.method id policy pool) (problematic l.method id d) := by
  apply start s a
  intro log ok slots run_
  rcases Scheduled.leading l.lock s.methods.lock a run_ with ⟨raw,xs,rfl⟩ | ⟨v,got,yes,prefix_,rfl⟩
  · exact .inl (.here (.shape raw))
  · by_cases valid : Valid l.method v
    · exact .inr ⟨v,valid,yes,prefix_,rfl⟩
    · exact .inl (.here (.invalid got valid))

omit a in
theorem Pass.round (law : Answers l id d) :
    Follows d p policy l.loop.bindings.script (initial id pool policy) (Round l.method id policy pool) := by
  apply start s law.published
  intro log ok slots run_
  obtain ⟨value,loaded,rfl,queue,rfl⟩ := lock l.lock s.methods.lock law.lock run_
  exact ⟨value,law.queue value loaded,rfl,queue,rfl⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled
