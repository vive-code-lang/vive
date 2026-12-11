-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.PackedTranspose
import Vive.Core.Optimize.Loops.Lanes.Conversion
import Vive.C.Word

/-! Native loop reports and emitters share these batch sizes and grouping decisions. -/
namespace Vive.Core.Native

open Loops.Lanes

namespace PrefixLanes

def singleCell (scan : StoredPrefix) : Bool :=
  (scan.src.layout.bytes >= 4 && scan.op == .mul) ||
  (scan.src.layout == .u64le && (scan.op matches .least | .greatest))

/-- Return the lanes per vector and the vectors per backedge. Grouping
    larger cells shares the loop test while each vector commits
    its carry and stores before the next load. -/
def grouping (plan : Plan p) (scan : StoredPrefix) : Nat × Nat :=
  let n := if scan.output matches .extrema .. then plan.groupWidth else plan.naturalBatch
  if singleCell scan then (1,n*4)
  else (n, if scan.src.layout.bytes >= 4 then 4 else 1)

end PrefixLanes

namespace PackedLanes

/-- When even half the record exceeds a natural batch, work in squares.
    Otherwise leave the compiler a full group to vectorize. -/
def mapLanes (plan : Plan p) : Nat := Id.run do
  let batch := Thunk.mk fun _ => plan.naturalBatch
  for read in plan.body.reads do
    if !read.contiguous then
      if let some (stream,_) := read.field? then
        if stream.fields > 2 * batch.get then return PackedTranspose.tileLanes
  return PackedTranspose.recordLanes

end PackedLanes

namespace LoopLanes

def condition (arg : Arg → String) (t : Loops.Lanes.Condition) : String :=
  let value : ConditionInput → String
    | .word x => arg x
    | .extent i => arg (.reg i) ++ ".len"
  C.compare t.cmp (value t.left) (value t.right)

/-- Fixed groups stage their writes. A prechecked group can write a
    shorter range directly and still has fixed capacity for FP observations. -/
inductive Batch where
  | fitted (length : String)
  | fixed (length : Nat)
  | floating
  | checked (proof : ConversionPreflight)
  | guarded

def Batch.extent : Batch → String
  | .fitted n => n
  | .fixed n => toString n
  | .floating => "VV_IEEE_GROUP"
  | .checked _ => "lane_batch"
  | .guarded => "lane_count"

def Batch.capacity : Batch → String
  | .checked _ | .guarded => Batch.floating.extent
  | batch => batch.extent

inductive TableAccess
  | indirect
  | flat
  | grouped
  deriving BEq

structure Grouping where
  batch : Batch
  tests : Array Test
  effects : FloatingEffects
  period : Option Nat
  tables : TableAccess

def Grouping.direct (g : Grouping) := g.batch matches .fitted _

def Grouping.tableTail (g : Grouping) := g.tables == .grouped && g.period.isNone

def Grouping.replay (g : Grouping) (lanes := PackedTranspose.recordLanes) : Grouping :=
  let size := if lanes == PackedTranspose.recordLanes then Batch.floating else .fixed lanes
  { g with batch := if g.direct then .fitted size.extent else size }

def grouping (plan : Plan p) (slots : Array Slot) : Grouping :=
  let effects := plan.floatingEffects
  let compact := plan.compactionWidth?
  let total := plan.fittedMap || plan.fittedReduction
  let direct := total && compact.isNone && !effects.staged
  let gather := direct && plan.hasGather && plan.reductions.isEmpty && !plan.hasFloat
  let tests := plan.pendingTests
  let tables : TableAccess := Id.run do
    if plan.hasFloat then return .indirect
    let mut typed := false
    for (i,_) in plan.tables do
      let ty := slots[i]!.ty
      if ty matches .array .. | .buf .. then return .flat
      if !ty.isByteView then typed := true
    return if gather && typed && tests.isEmpty then .grouped else .indirect
  let period := (plan.packedWord?.bind PackedWord.period?) <|> plan.samplePeriod? <|> do
    guard (gather && tables == .indirect)
    return plan.groupWidth
  let batch := if direct then Batch.fitted "lane_count" else
    if effects.staged then .floating else .fixed (compact.getD plan.groupWidth)
  { effects, period, batch, tables, tests }

/-- Short inputs cannot enter a checked conversion or compaction group. -/
def minimumCount (plan : Plan p) (groups : Thunk Grouping) (minimum : Nat) :=
  let minimum := max minimum (plan.compactionWidth?.getD 0)
  if !plan.tables.isEmpty && groups.get.tableTail then 1
  else if plan.hasFloat && plan.fittedMap && groups.get.effects.mayRefuse then
    max minimum (PackedLanes.mapLanes plan) else minimum

def vectorize := "#pragma clang loop vectorize(assume_safety)"

def independence (gnu : Bool) : Array String :=
  #["#ifdef __clang__",vectorize] ++
    (if gnu then #["#elif defined(__GNUC__)","#pragma GCC ivdep"] else #[]) ++ #["#endif"]

end LoopLanes
end Vive.Core.Native
