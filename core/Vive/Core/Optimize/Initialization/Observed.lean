-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Initialization.Written

namespace Vive.Core.Initialization

abbrev ZeroRanges := List (Nat × Nat)
abbrev Plan := Std.HashMap Nat ZeroRanges

structure Observed where
  reads : Std.HashSet Nat := {}
  /-- Intersection of completed writes at every opaque use or publication. -/
  escapes : Option Written := none

namespace Observed

def individual (o : Observed) :=
  o.reads.toList.filter fun i => o.escapes.all (·.contains i)

/-- Form the complement of the written offsets. Supply them in ascending
    order, and accumulate the gaps alongside individual observed reads. -/
def gaps (words first : Nat) : List Nat → ZeroRanges → ZeroRanges
  | [], acc => if first < words then (first,words) :: acc else acc
  | next :: rest, acc =>
    let acc := if first < next then (first,next) :: acc else acc
    gaps words (next+1) rest acc

def intervals (o : Observed) (words : Nat) (sparse : List Nat) : ZeroRanges :=
  let stores := sparse.map fun i => (i,i+1)
  match o.escapes with
  | none => stores
  | some w => gaps words w.contiguous w.other.toList.mergeSort stores

def push (r : Nat × Nat) (acc : ZeroRanges) :=
  match acc with
  | (first,last) :: more => if r.1 ≤ last then (first,max r.2 last) :: more else r :: acc
  | [] => [r]

def merge : ZeroRanges → ZeroRanges → ZeroRanges
  | [], acc => acc.reverse
  | r :: rest, acc => merge rest (push r acc)

/-- Missing defaults are emitted on allocation success, before any branch can
    replace one. Distinguish a literal observation from publication of the
    whole owner. Preserve demand-zero allocation for default-heavy storage. -/
def ranges (o : Observed) (words : Nat) : Option ZeroRanges :=
  let sparse := o.individual
  let missing := sparse.length + o.escapes.elim 0 (fun w => words-w.size)
  if missing == 0 then some []
  -- Charge an explicit zero store and its possible first touch against the
  -- default stores the overwrite route can avoid.
  else if missing > words-missing then none
  else some (merge ((o.intervals words sparse).mergeSort (fun a b => a.1 ≤ b.1)) [])

end Observed

end Vive.Core.Initialization
