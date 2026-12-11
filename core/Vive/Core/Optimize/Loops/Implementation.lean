-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Ordered.Plan
import Vive.Core.Optimize.Loops.Lanes
import Vive.Core.Optimize.Loops.Channels
import Vive.Core.Optimize.Loops.Affine.Tiling
import Vive.Core.Optimize.Loops.Affine.Point
import Vive.Core.Optimize.PrefixScan
import Vive.Core.Optimize.RepeatedStores
import Vive.Core.Optimize.ShiftRuns
import Vive.Core.Optimize.ExchangeRuns
import Vive.Core.Optimize.ByteMoveRuns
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

inductive LapSchedule (p : CheckedProc) (stored : StoredWord.Plan p) where
  | structured (plan : StructuredLoop.Loop p)
  | peeled (plan : StructuredLoop.ShortTrip p)
  | fitted (plan : CountedAccess.Loop p stored)

/-- The recipe and its legality evidence belong to the checked worker being lowered. -/
inductive Implementation (p : CheckedProc) (stored : StoredWord.Plan p) where
  | ordered (plan : Ordered.Plan p)
  | lanes (plan : Lanes.Plan p)
  | callLanes (choices : Lanes.CallChoices p)
  | splitLanes (split : Lanes.Split p)
  | channels (plan : Channels.Plan)
  | affine (plan : Affine.Approved p)
  | lap (plan : LapSchedule p stored)
  | strip (plan : StripLoop.Loop p)
  | version (plan : Optimizer.Version p)
  | copy (plan : BoundedCopy.Site p)
  | repeatStore {head : Nat} (plan : RepeatedStores.Loop p head)
  | exchange {head : Nat} (plan : ExchangeRuns.Loop p head)
  | move {head : Nat} (plan : ByteMoveRuns.Loop p head)
  | countShifts {head : Nat} (plan : ShiftRuns.Loop p head)
  | scan (plan : Optimizer.PrefixScan p)
  | finiteFma (plan : FiniteFma.Row)
  | counterCycle (plan : CounterCycles.Rewrite)
  | linearFold (plan : LinearByteFold.Plan)
  | record (words : List Nat) (plan : RecordValidation.Plan)
  deriving Inhabited

def Implementation.kind : Implementation p stored → Kind
  | .ordered (.shared ..) => .span
  | .ordered _ => .ordered
  | .lanes _ | .splitLanes _ | .callLanes .. => .lanes
  | .channels _ => .channels
  | .affine _ => .affine
  | .lap (.structured _) => .structured
  | .lap (.peeled _) => .short
  | .lap (.fitted _) => .counted
  | .strip _ => .strip
  | .version _ => .version
  | .copy _ => .copy
  | .repeatStore _ => .repeatStore
  | .move _ | .exchange _ => .move
  | .countShifts _ => .countShifts
  | .scan (.masked _) => .byteRun
  | .finiteFma _ => .finiteFma
  | .counterCycle _ => .counterCycle
  | .scan (.predicate _) | .scan (.packed _) => .predicate
  | .scan (.equalFields _) | .scan (.literal _) => .equalFields
  | .linearFold _ => .linearFold
  | .record .. => .record

end Vive.Core.Loops
