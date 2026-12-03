-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Mask

/-! Execution of the native emitter's pthread mask plan. Requests
    may arrive at every boundary. Delivery depends on the host's policy
    and a pending request. The body fragments model synchronous code
    that preserves the mask through their ordinary control transfers.
    C compilation, pthread behavior and external callbacks realize
    these assumptions. -/
namespace ViveProofs.Protocols.Native

open Vive.Core.Native.Mask

/-- The host can request or deliver at any stage. The final boundary
    includes delivery when pthreads restore an enabled state. -/
structure Host where
  request : Statement → Bool
  deliver : Statement → Bool
  disable : Bool
  acquire : Bool
  restore : Bool

inductive Exit
  | running
  | cancelled
  | aborted
  | refused (result : String)
  | returned (result : String)
  deriving DecidableEq

def failure : Guard → Exit
  | .parent f => .refused f
  | .child => .aborted

inductive Visit
  | acquire
  | stage (phase : Phase)
  deriving DecidableEq

abbrev Visits := List (Visit × Bool)

structure Report where
  enabled : Bool
  pending : Bool
  exit : Exit
  visits : Visits := []

def Report.record (r : Report) (lines : Visits) := {r with visits := lines ++ r.visits}

structure State where
  enabled : Bool
  pending : Bool
  saved : Bool := false
  active : Bool := true

def finish (s : State) (out : Exit) : Report := {enabled := s.enabled, pending := s.pending, exit := out}

def State.arrive (s : State) (h : Host) (op : Statement) := {s with pending := s.pending || h.request op}

def State.interrupted (s : State) (h : Host) (op : Statement) :=
  s.enabled && s.pending && h.deliver op

/-- Interpret the same statements that the emitter renders. A rejected
    private acquisition skips its body. A failed caller disable declines
    before acquiring. A failed restore or child disable aborts. -/
def run (h : Host) (initial : State) : List Statement → Report
  | [] => finish initial .running
  | op::ops =>
    let s := initial.arrive h op
    if s.interrupted h op then finish s .cancelled else
    match op with
    | .disable guard =>
      if h.disable then run h {s with enabled := false, saved := s.enabled} ops else finish s (failure guard)
    | .acquire _ => (run h {s with active := h.acquire} ops).record [(.acquire,s.enabled)]
    | .work label _ =>
      let after := run h s ops
      if s.active then after.record [(.stage label,s.enabled)] else after
    | .endAcquire => run h {s with active := true} ops
    | .restore => if h.restore then run h {s with enabled := s.saved} ops else finish s .aborted
    | .finish value => finish s (.returned value)

def stages : Visits := [(.stage .prepare,false),(.stage .invoke,false),(.stage .retire,false),(.stage .publish,false)]

def visits (body : Region) (acquired : Bool) : Visits :=
  if body.refusal.isSome then (.acquire,false) :: (if acquired then stages else []) else stages

def waiting (h : Host) (r : Region) (pending : Bool) :=
  r.steps.foldl (fun p op => p || h.request op) pending

/-- The complete region visits each phase while disabled, in order, or
    reaches restoration directly after a refused acquisition. -/
theorem region (r : Region) (h : Host) (prior pending : Bool) (tail : List Statement) :
    run h {enabled := false,pending,saved := prior} (r.steps ++ tail) =
      (run h {enabled := false,pending := waiting h r pending,saved := prior} tail).record (visits r h.acquire) := by
  cases ht : r.refusal <;> cases ha : h.acquire <;>
    simp [run,Region.steps,Region.body,ht,ha,State.arrive,State.interrupted,visits,stages,waiting,Report.record]

end ViveProofs.Protocols.Native
