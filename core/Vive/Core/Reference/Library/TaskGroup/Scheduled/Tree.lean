-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Dispose

/-! Project every completed task dispatcher to a tree of
    synchronized lanes, carrying the exact journal at every
    recursive branch and both handle lifetimes at each fork. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Interleaving.Hosted (Driver)
open Dialogue (Env Method)
open Dialogue.Scheduled (Route Needs Summary return_ prior call)
open Vive.Memory (Interleave)
open Workers (Bindings First actual half)
variable {l : Workers.Linked prog p q} {u : Scope} {d : Driver σ}

variable {e : Env} {pool : Nat} {count : UInt64}
  (s : Team l) (h : Publication p d)
open Dialogue.Scheduled (Exception)
variable {except : Exception Mark}

def Finished (l : Workers.Linked prog p q) (u : Scope) (policy : RunPolicy) (pool : Nat) (count : UInt64)
    (xs : List Mark) (tag : Bool) (out : Slots) :=
  tag = true ∧ out = actual u pool count ∧ TeamLog l.lane.method u.id policy pool count xs

variable (self_ : Machine.findProc p q.decl.name = .ok q)
include s h self_

theorem Team.launch (alert : Detects l.lane.method u.id d except) (came : First u pool count 2 e) (many : 1 < count)
    (first : Probed l u d policy pool (half count)) (second : Probed l u d policy pool (count-half count)) :
    Sees d p policy (fork l.bindings) e (prior (Finished l u policy pool count) (retain u.id)) except := by
  constructor
  · apply s.dispose h alert came
    intro xs one
    exact ⟨rfl,rfl,.denied many one⟩
  · intro a b v w xs ys merged left right order
    rw [came.left,recursive l self_] at left
    rw [came.right,recursive l self_] at right
    rcases Disrupted.merged order (first _ _ _ left) (second _ _ _ right)
        (fun t => t.2.2.honest) (fun t => t.2.2.honest) with fault | ⟨⟨rfl,lret,children⟩,⟨rfl,rret,others⟩⟩
    · exact alert fault
    apply Exception.normal
    rw [came.left,came.right]
    refine ⟨rfl,rfl,lret,rret,?_⟩
    apply s.dispose h (alert.after (Honest.interleave order children.honest others.honest)) came
    exact ⟨rfl,rfl,.forked many children others order⟩

private theorem execute (came : First u pool count 0 e)
    (less : ∀ n : UInt64, n.toNat < count.toNat → Probed l u d policy pool n) :
    Sees d p policy (route l.bindings) e (Finished l u policy pool count) (problematic l.lane.method u.id d) := by
  simp only [Sees,route,Needs,came.positive,decide_eq_true_eq]
  split
  · rename_i many
    obtain ⟨_,left,_,right,_⟩ := Workers.split_count many
    exact s.prepare h came fun _ x => s.launch h self_ (Detects.start.after honest_retain) x many (less _ left) (less _ right)
  · rename_i small
    exact s.fallback h Detects.start came fun _ one => ⟨rfl,rfl,.single small one⟩

theorem Team.probed (count : UInt64) : Probed l u d policy pool count := by
  let e := Env.initial (Workers.seed u pool count) {} policy
  have came : First u pool count 0 e := rfl
  have rule := execute s h self_ (policy := policy) came (fun n _ => Team.probed n)
  rw [←s.same] at rule
  intro log tag out ran
  rcases s.plan.covers (e := e) rule ran with bad | ⟨xs,ys,b,slots,rfl,⟨rfl,rfl,tree⟩,rfl,ok,result⟩
  · exact .inl bad
  · exact .inr ⟨ok,result,by simpa using tree⟩
termination_by count.toNat

omit h self_
variable (supply : Supplies l u.id d) (found_ : Machine.findProc p q.decl.name = .ok q)
include supply found_

theorem Team.visited (count : UInt64) : Visited l u d policy pool count :=
  fun xs tag slots ran => (s.probed supply.published found_ count xs tag slots ran).resolve_left supply.toAnswers.intact

/-- An ordinary return of the dispatcher under any worker selector
    admits a single journal covering both the source tree and the
    chronological state transitions. -/
theorem Team.scheduled {a : Scheduler.Activation} (outer : a.stack = [])
    (initial_ : a.frame = Machine.frame q (actual u pool count))
    (run_ : Interleaving.Hosted.run d p cfg policy (.active a) (w,before) fuel admit =
      .ok (.returned (.returned tag slots) grants banks,v,after)) :
    tag = true ∧ Prefix (actual u pool count) slots ∧ ∃ xs, TeamLog l.lane.method u.id policy pool count xs ∧
      Interleaving.CallTree.Record observe d p cfg policy admit (.active a) w before fuel
        (.returned (.returned tag slots) grants banks) v after xs ∧
      Interleaving.CallTree.Flow observe d p policy w.memory before xs v.memory after := by
  obtain ⟨xs,record_,came,trace⟩ := (Interleaving.CallTree.executed outer observe).mp run_
  rw [initial_] at came
  obtain ⟨ok,ret,log⟩ := s.visited supply found_ count _ _ _ came
  exact ⟨ok,ret,xs,log,record_,trace⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled
