-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Take

/-! Every completed scheduled lane has a job-by-job local
    journal. Each fill publishes the original ticket and the
    exact result of the corresponding isolated callback. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Claim (Request)
open SharedCell (acquired restored)
open Dialogue (Env)
open Dialogue.Scheduled (call prior)
open Interleaving.Hosted (Driver)
variable {f : Dialogue.Method p dst} {d : Driver σ} {l : Lane.Linked prog p q} {id : Lane.Handles}
  {r : Request} {e : Env} (s : Pass l) (a : Answers l id d)

include s a

theorem Pass.lane {log : List Mark} (run_ : run d p policy q (id.args pool) log tag slots) :
    tag = true ∧ Prefix (id.args pool) slots ∧ LaneLog l.method id policy pool log := by
  have round_ := s.round (policy := policy) (pool := pool) a
  unfold Follows at round_
  rw [←s.same] at round_
  obtain ⟨xs,ys,b,out,rfl,now,more⟩ := s.plan.follows (e := initial id pool policy) round_ run_
  cases now with
  | done skip =>
    obtain ⟨rfl,status,seen⟩ := more
    rw [List.append_nil]
    exact ⟨status,seen,.done skip⟩
  | @work ok v r has task =>
    obtain ⟨pool_,i,val,rest,sel,rfl,tail⟩ := more
    obtain ⟨same,pos,item⟩ := sel
    have pool_eq : r.pool = pool_ := Option.some.inj same
    have index_eq : r.index = i := Value.word.inj (Option.some.inj pos)
    have v_eq : Lane.outcome ok v = val := Option.some.inj item
    subst pool_; subst i; subst val
    obtain ⟨status,see,began_⟩ := Pass.lane (pool := r.pool) (log := rest) tail
    refine ⟨status,see,?_⟩
    simpa [delivered] using LaneLog.work has task began_
termination_by log.length
decreasing_by
  simp_all only [List.length_append,List.length_cons]
  omega

end Vive.Core.Reference.Library.TaskGroup.Scheduled
