-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Generated.Paths

/-! Once a pthread launch succeeds, a worker selection observes a single atomic call whenever the chosen worker is still active. Rejoin consumes both typed results only at their common terminal state. For zero input, completion requires a left selection followed by two right selections. -/
namespace Vive.C.Sync.TaskPair.Generated

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Callback.Workers (Program Mode Return concrete)
open Native (TestHead LiveHead TestPair LivePair Branch Cursor Run Descriptor Holds)
open Atomic (Heap)
variable {p : Program} {x : Keys} {h : Heap}

def phase (x : Keys) := Phase.start (zero x.count)
def log (x : Keys) (ss : List Side) := notes x (opening ++ (phase x).log ss ++ retiring)

def launched (c : Config) (x : Keys) (ss : List Side) (h : Heap) :=
  if ((phase x).after_ ss).finished then some (answer x.count (some (c.result x.count)) (log x ss) h) else none

variable (pl : PlanAt p sym c (zero x.count)) (lib : Atomic.Checked text) (fit : bound p ≤ n)

include pl lib fit in
theorem PlanAt.launch (free : h x.token = none) (ss : List Side) :
    run p n text sym x.count (some x.token) true ss h = launched c x ss h := by
  have pre := pl.opened (h := h) lib fit
  have forks := Generated.entered (x := x) pl.active (enough fit)
  obtain ⟨u,here,ph,tour⟩ := rounds (x := x) (h := h) lib (enough fit) pl.closure.transitions pl.closure.first_ ss
  change u.phase = (phase x).after_ ss at ph
  change Native.schedule _ _ _ (pl.team.map x) (scene h x (Phase.start (zero x.count))) ss =
    some ⟨(pair u.team).map x,notes x ((phase x).log ss),scene h x u.phase⟩ at tour
  cases end_ : u.phase.finished with
  | false =>
    have more : ¬ ((pair u.team).map x).stopped := by
      rw [Native.Pair.stopped_eq]
      have stop_ := Reader.Closed.returned pl.closure.transitions here
      change (pair u.team).stopped = _ at stop_
      simp [stop_,end_]
    simp [run,pre,Native.go,Native.together,forks,tour,Native.unfinished more,launched,←ph,end_]
  | true =>
    rw [Reader.Closed.final_ pl.closure.transitions here end_] at tour
    have merge := Native.rejoined pl.joined x
    have tail := resumed lib fit pl.done_ free u.phase
    simp [run,pre,Native.go,Native.together,forks,tour,merge,tail,launched,←ph,end_,Run.prepend,answer,log,notes,expression_eq]

def expected (c : Config) (n : UInt64) (pick : Option UInt64) (start_ : Bool) (ss : List Side) (h : Heap) :=
  if pick.isSome && start_ then launched c (keys n pick) ss h
  else some (answer n (c.answer n pick start_) (history n pick start_ 0) h)

theorem Plan.result (plan : Plan p sym c) (checked : Atomic.Checked text) (len : bound p ≤ n) (free : Fresh h a) :
    run p n text sym arg a launch_ ss h = expected c arg a launch_ ss h := by
  have one := plan (zero arg)
  cases a
  · exact one.denied (x := keys arg none) checked len
  · rename_i key
    cases launch_
    · exact one.unstarted (x := keys arg (some key)) checked len (free _ rfl).1
    · exact one.launch (x := keys arg (some key)) checked len (free _ rfl).1 ss

end Vive.C.Sync.TaskPair.Generated
