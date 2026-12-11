-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.OrderedQueue

namespace Vive.Analysis

/-- Limit remembered owner facts per edge. Dropping a fact keeps the original
    access checked and bounds the cost of intersections at wide joins. -/
def factLimit : Nat := 32

@[inline] def factAt (a : Array (Option α)) (i : Nat) : Option α := (a[i]?).join

/-- Visit an index range without allocating a list of labels. -/
@[specialize] def Flow.allIndices (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && Flow.allIndices p n

/-- Check a forward solution independently of the visitation order. A reachable
    label must account for *every* incoming edge, including loop backedges. -/
def closedBy (covers : α → α → Bool) (entry : α)
    (transfer : Nat → α → List (Nat × α)) (a : Array (Option α)) : Bool :=
  (factAt a 0).any (covers · entry) &&
    Flow.allIndices (fun pc => (factAt a pc).all fun f =>
      (transfer pc f).all fun (dst, out) => (factAt a dst).any (covers · out)) a.size

def closed [BEq α] (entry : α) (join : α → α → α)
    (transfer : Nat → α → List (Nat × α)) (a : Array (Option α)) : Bool :=
  closedBy (fun stored out => stored == out || join stored out == stored) entry transfer a

/-- A changed input needs another visit. An equal row leaves the worklist alone. -/
@[inline] def changed? [BEq α] (old next : α) : Option α :=
  if old == next then none else some next

@[inline] private def mergeUpdate? [BEq α] (merge : Nat → Nat → α → α → α)
    (pc dst : Nat) (old incoming : α) : Option α :=
  if old == incoming then none else changed? old (merge pc dst old incoming)

/-- Worklist result before closure validation, with the number of blocks visited. -/
@[specialize] private def runWorklist (size : Nat) (entry : α) (update : Nat → Nat → α → α → Option α)
    (transfer : Nat → α → List (Nat × α))
    (first : β) (take : β → Option (Nat × β)) (push : Nat → β → β) : Nat × Option (Array (Option α)) := Id.run do
  if size == 0 then return (0,none)
  let mut facts := (Array.replicate size (none : Option α)).set! 0 (some entry)
  let mut pending := first
  let mut queued := (Array.replicate size false).set! 0 true
  for visit in [:32 * size + 1] do
    let some (pc,rest) := take pending | return (visit,some facts)
    pending := rest
    queued := queued.set! pc false
    let some input := facts[pc]! | continue
    for (dst, out) in transfer pc input do
      -- A conservative transfer can enumerate an impossible outcome whose
      -- target was never required to exist by the checker.
      if dst ≥ size then return (visit+1,none)
      let next ← match facts[dst]! with
        | none => pure out
        | some old =>
          let some row := update pc dst old out | continue
          pure row
      facts := facts.set! dst (some next)
      unless queued[dst]! do
        pending := push dst pending
        queued := queued.set! dst true
  return (32*size+1,none)

/-- Domains with their own change detection can decline an update directly. -/
opaque iterateChanges (size : Nat) (entry : α) (update : Nat → Nat → α → α → Option α)
    (transfer : Nat → α → List (Nat × α)) : Nat × Option (Array (Option α)) :=
  runWorklist size entry update transfer [0] (fun | [] => none | pc :: rest => some (pc,rest)) List.cons

opaque iterate [BEq α] (size : Nat) (entry : α) (merge : Nat → Nat → α → α → α)
    (transfer : Nat → α → List (Nat × α)) : Nat × Option (Array (Option α)) :=
  iterateChanges size entry (mergeUpdate? merge) transfer

open Worklist.Ordered (Queue) in
/-- Widen in increasing PC order. The worklist's membership mask
    ensures that each pending instruction occurs only once. -/
opaque iterateInSourceOrder [BEq α] (size : Nat) (entry : α) (merge : Nat → Nat → α → α → α)
    (transfer : Nat → α → List (Nat × α)) : Nat × Option (Array (Option α)) :=
  runWorklist size entry (mergeUpdate? merge) transfer (Queue.singleton 0) (Queue.pop id) (Queue.insert id)

/-- Unreached labels have no facts. Exhaustion abandons the entire analysis;
    a partially visited CFG must never license removal of a check. -/
def forward [BEq α] (size : Nat) (entry : α) (join : α → α → α)
    (transfer : Nat → α → List (Nat × α)) : Option (Array (Option α)) := do
  let a ← (iterate size entry (fun _ _ => join) transfer).2
  if closed entry join transfer a then return a else none

end Vive.Analysis
