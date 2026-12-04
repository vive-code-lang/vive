-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Trace

/-!
# Dynamic handle identities and exactly-once joins

Number successive creations at an address from zero. A join
uses the same index in the creation sequence and in both lists
of arm invocations. Every later join at the same path has a
larger generation. An OS may reuse a handle after its join.
-/
namespace Vive.C.Service.Body.Scheduling.Threads

structure Identity where
  site : Path
  generation : Nat
  deriving DecidableEq

def createID (path : Path) (past : List Event) := Identity.mk path (handles path .frame past).length

def joinID (path : Path) (past : List Event) := Identity.mk path (joined path past).length

theorem Ledger.fresh (log : Ledger p none (past ++ e::future) t) (ok : Normal past)
    (birth : Event.use e p = .create h) : createID p past = joinID p past := by
  obtain ⟨before,after,prefix_,step,_⟩ := log.prefix_
  rw [birth] at step
  rw [step.1] at prefix_
  rw [createID,joinID,prefix_.reclaimed ok]

theorem Ledger.matched (log : Ledger p none (past ++ e::future) t) (ok : Normal past)
    (release : Event.use e p = .retire h l r) (thread : h.parallel) (point : Point) :
    (Threads.handles p point past)[(joinID p past).generation]? = some h := by
  rw [log.incarnation ok release thread point]
  simp [joinID]

theorem next_generation (release : Event.use e p = .retire h l r) (thread : h.parallel) :
    (joinID p past).generation < (joinID p (past ++ e::rest)).generation := by
  simp [joinID,joined,retirements,List.filterMap_append,List.filter_append,release,retired,thread]

theorem unique_join (release : Event.use e p = .retire h l r) (thread : h.parallel) :
    joinID p past ≠ joinID q (past ++ e::rest) := by
  intro same
  have paths_ := congrArg Identity.site same
  change p = q at paths_
  cases paths_
  have size := next_generation (past := past) (rest := rest) release thread
  rw [same] at size
  exact Nat.lt_irrefl _ size

theorem History.prior (log : History defs s (past ++ e::future) t) : Normal past := by
  induction past generalizing s with
  | nil => simp [Normal]
  | cons a past ih =>
    cases log with
    | next _ rule more =>
      intro v mem
      rcases List.mem_cons.mp mem with first | later
      · subst v
        cases op : a.action <;> try rfl
        have hit := rule.response
        simp only [response,op] at hit
        have exit_ := of_decide_eq_true hit
        have := (more.stopped (by rw [exit_]; rfl)).1
        simp at this
      · exact ih more _ later

theorem Recorded.matched (run : Recorded defs input cfg pick k (past ++ e::future) s)
    (release : Event.use e p = .retire h l r) (thread : h.parallel) (point : Point) :
    (handles p point past)[(joinID p past).generation]? = some h := by
  have log := run.path p
  obtain ⟨_,_,_,history⟩ := run
  exact log.matched history.prior release thread point

end Vive.C.Service.Body.Scheduling.Threads
