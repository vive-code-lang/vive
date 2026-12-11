-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Select
import Vive.Core.Optimize.Loops.Facts
import Vive.Core.Optimize.Loops.Storage.Plan

/-! Plans and observations for one checked worker. -/
namespace Vive.Core.Loops

/-- All candidate payloads refer to this one final checked procedure. The
    original graph provides the fallback for every version and every target. -/
structure Plans (p : CheckedProc) (stored : StoredWord.Plan p) where
  info : Info p
  facts : Array (Facts p)
  entryBounds : Std.HashSet Nat
  wordTests : Std.HashSet Nat
  storage : Storage.Plan p
  offers : Array (Offer p stored)
  peeled : Array (Offer p stored)
  sourceInstructions : Nat
  policy : Policy := {}
  affineAssessments : Thunk (Array Affine.Assessment)
  pairedReads : Std.HashSet Nat := {}
  entryProducts : Std.HashSet (Nat × CountedAccess.Need) := {}

def Plans.remainingNeeds (plans : Plans p stored) (loop : CountedAccess.Loop p stored) :=
  loop.needs.filter fun need => !plans.entryProducts.contains (loop.head,need)

def Facts.knownLaps (f : Facts p) : Option Nat := do
  let trip ← f.trip
  let .lit limit := trip.limit | none
  let rec ← f.recurrences.find? (·.home == trip.counter)
  let (_, .literal first) ← rec.initial.head? | none
  guard (rec.initial.all fun (_,v) => v == .literal first)
  trip.count? first.toNat limit.toNat

/-- An ordinary nested loop can keep its checked side exits inside a C
    loop. A constant outer trip lets LLVM specialize inner bounds. Match
    only regions that already occupy a contiguous lexical interval. -/
def Plans.fixedNests (plans : Plans p stored) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  for r in plans.info.regions, f in plans.facts do
    if r.children.isEmpty || !f.guards.isEmpty || f.knownLaps.getD 0 < 2 then continue
    let #[back] := r.latches | continue
    let .jump head := p.code[back]! | continue
    if head == r.header && r.size == back + 1 - head &&
        r.members[0]? == some head && r.members.back? == some back then
      out := out.push (head,back)
  return out

end Vive.Core.Loops
