-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Ordered
import Vive.Core.Optimize.Loops.Lanes
import Vive.Core.Optimize.Loops.Channels
import Vive.Core.Optimize.Loops.Affine.Tiling
import Vive.Core.Optimize.Patterns
import Vive.Core.Optimize.Versions
import Vive.Core.Optimize.CounterCycles
import Vive.Core.Optimize.CountedAccess
import Vive.Core.Optimize.BoundedCopy
import Vive.Core.Optimize.StructuredLoop.Plan
import Vive.Core.Optimize.FiniteFma
import Vive.Core.Optimize.RecordValidation
import Vive.Core.Optimize.LinearByteFold.Recipe
import Vive.Core.StripLoop

namespace Vive.Core.Loops

inductive Kind where
  | ordered | span | lanes | affine | channels
  | structured | short | counted | strip | version
  | copy | repeatStore | move | countShifts | byteRun | record
  | finiteFma | linearFold | counterCycle | predicate | equalFields
  deriving BEq, Hashable, Repr, Inhabited

/-- The recipe and its legality evidence belong to the checked worker being lowered. -/
inductive Implementation (p : CheckedProc) (stored : StoredWord.Plan p) where
  | ordered (plan : Ordered.Plan p)
  | span (plan : Ordered.Counted)
  | lanes (plan : Lanes.Plan p)
  | channels (plan : Channels.Plan)
  | affine (plan : Affine.Plan p)
  | structured (plan : StructuredLoop.Loop p)
  | short (plan : StructuredLoop.ShortTrip p)
  | counted (plan : CountedAccess.Loop p stored)
  | strip (plan : StripLoop.Loop p)
  | version (plan : Optimizer.Version p)
  | copy (plan : BoundedCopy.Site p)
  | repeatStore {head : Nat} (plan : RepeatedStores.Loop p head)
  | move {head : Nat} (plan : ByteMoveRuns.Loop p head)
  | countShifts {head : Nat} (plan : ShiftRuns.Loop p head)
  | byteRun (plan : BytePredicateRun.Plan)
  | finiteFma (plan : FiniteFma.Row)
  | counterCycle (plan : CounterCycles.Rewrite)
  | predicate (plan : BytePredicates.Plan)
  | equalFields {head : Nat} (plan : EqualFields.Prefix p head)
  | linearFold (plan : LinearByteFold.Plan)
  | record (words : List Nat) (plan : RecordValidation.Plan)
  deriving Inhabited

def Implementation.kind : Implementation p stored → Kind
  | .ordered _ => .ordered
  | .span _ => .span
  | .lanes _ => .lanes
  | .channels _ => .channels
  | .affine _ => .affine
  | .structured _ => .structured
  | .short _ => .short
  | .counted _ => .counted
  | .strip _ => .strip
  | .version _ => .version
  | .copy _ => .copy
  | .repeatStore _ => .repeatStore
  | .move _ => .move
  | .countShifts _ => .countShifts
  | .byteRun _ => .byteRun
  | .finiteFma _ => .finiteFma
  | .counterCycle _ => .counterCycle
  | .predicate _ => .predicate
  | .equalFields _ => .equalFields
  | .linearFold _ => .linearFold
  | .record .. => .record

end Vive.Core.Loops
