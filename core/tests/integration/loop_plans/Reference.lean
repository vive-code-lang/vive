import Vive.Core.Optimize.EffectSummary
import Vive.Core.Optimize.Loops.Facts
import Vive.Compiler.Load
import Vive.Core.Optimize.Loops.Lanes
import Vive.Core.Optimize.Loops.Lanes.Evaluation
import Vive.Core.Reference.Machine

open Vive.Core Vive.Core.Reference

private def require (condition : Bool) (reason : String) : IO Unit :=
  unless condition do throw (IO.userError reason)

private def bytes (data : List Nat) := ByteArray.mk (data.map Nat.toUInt8).toArray

private def view (region len : Nat) : Option Reference.Value := some (.byteView ⟨region, 0, len⟩)
private def word (n : Nat) : Option Reference.Value := some (.word n.toUInt64)

private def atLane (plan : Loops.Lanes.Plan p) (frame : Machine.Frame) (mem : Memory)
    (ordinal : Nat) : Loops.Lanes.Inputs :=
  {slots := frame.slots, mem, cursors := plan.cursors, ordinal}

/-- Materialize the selected map's checkpoint. The three cursors advance
    together, and last-lane scalar writebacks read the pre-commit snapshot. -/
private def commitGroup (plan : Loops.Lanes.Plan p) (frame : Machine.Frame) (m : Memory) :
    Option (Machine.Frame × Memory) := do
  let width := plan.groupWidth
  let input := atLane plan frame m
  let prepared ← (List.range width).mapM fun k => plan.body.prepareWrites? (input k)
  let last := input (width-1)
  let terms ← plan.body.prepare? last
  let mut slots := frame.slots
  for (home,v) in plan.writebacks do
    slots := slots.set! home (some (.word (← v.eval? last terms)))
  for home in plan.cursors do
    slots := slots.set! home (some (.word ((← (readArg frame.slots (.reg home)).toOption) + width.toUInt64)))
  return ({frame with pc := plan.header, slots}, prepared.flatten.foldl (fun mem w => w.apply mem) m)

/-- Use the actual retained two-view sum. Failed preparations must leave the
    entire group untouched. The original checked graph then decides exactly
    which prefix, cursor and outcome to publish. -/
private def checkSum (program : Checked) (p : CheckedProc) (plan : Loops.Lanes.Plan p)
    (count bad : Nat) (marker short : Bool) : IO Unit := do
  let left := bytes ((List.range count).map fun i => if i == bad then (if marker then 99 else 250) else i%16)
  let right := bytes ((List.range count).map fun i => if i == bad then 10 else 1)
  let length := if short then count - 1 else count
  let dst := bytes (List.replicate (count+2) 173)
  let slots : Slots := #[view 0 count, view 1 count, view 2 length, word 0, word 0, word 0,
    word count, word 99]
  let m : Memory := {
    regions := #[left,right,dst], attempts := 11, owners := 3
    released := #[1], held := 2, hostReleased := #[("previous",7)] }
  let entry := Machine.frame p slots
  let prepared := (List.range count).mapM fun k => plan.body.prepareWrites? (atLane plan entry m k)
  let first := min (min bad length) count
  require (prepared.isSome == (first == count)) "lane preparation accepted or rejected the wrong sum"
  let (out, result) ← IO.ofExcept (Machine.exec program {} (32*count+8) entry [] m)
  let .returned ok final := out | throw (IO.userError "sum faulted")
  let expected := (List.range first).foldl (fun data i => data.set! i (left[i]! + right[i]!)) dst
  require (ok == (first == count) && result.regions.map (·.data) == #[left.data,right.data,expected.data])
    "reference sum changed an uncommitted byte"
  for home in plan.cursors do
    require ((← IO.ofExcept (readArg final (.reg home))) == first.toUInt64) "wrong refusal cursor"
  let mut advanced := 0
  let mut checkpoint := entry
  let mut published := m
  while advanced + plan.groupWidth ≤ count do
    let some (next, memory) := commitGroup plan checkpoint published | break
    checkpoint := next
    published := memory
    advanced := advanced + plan.groupWidth
  require (advanced == first / plan.groupWidth * plan.groupWidth) "wrong restart point"
  let (after, resumed) ← IO.ofExcept (Machine.exec program {} (32*count+8) checkpoint [] published)
  let .returned resumedOk resumedSlots := after | throw (IO.userError "group resume faulted")
  require (resumedOk == ok && resumed.regions.map (·.data) == result.regions.map (·.data))
    "scalar recovery duplicated or skipped a prior write"
  for home in plan.cursors do
    require ((← IO.ofExcept (readArg resumedSlots (.reg home))) == first.toUInt64) "wrong resumed cursor"
  if let some writes := prepared then
    let committed := writes.flatten.foldl (fun mem w => w.apply mem) m
    require (committed.regions.map (·.data) == result.regions.map (·.data) &&
      committed.released == result.released && committed.owners == result.owners &&
      committed.attempts == result.attempts && committed.held == result.held &&
      committed.hostReleased == result.hostReleased) "prepared sum diverged from checked state"

private def windows := "proc alter in data:bytes value:word ok = err =
  set value 42
  return err
end
pub proc reader in src:bytes token:owner value:word width:word again:word ok = err =
head:
  lt again 1 -> invoke joined
invoke:
  call alter src[0,width] value -> advanced joined
advanced:
  add again again 1
  jump head
joined:
  return err
end"

/-- The same target PC has different word values for a failed window check
    and a callee refusal. In both cases the caller keeps its unpassed owner. -/
private def checkWindows : IO Unit := do
  let graph ← IO.ofExcept (Vive.Compiler.fromSource windows)
  let p ← IO.ofExcept (graph.entry "reader")
  let some loop := (Loops.discover p).regions[0]? | throw (IO.userError "missing window loop")
  let some pre := loop.exits.find? (fun k => k.edge matches .from _ .preflight) |
    throw (IO.userError "missing preflight edge")
  let .from site _ := pre.edge | throw (IO.userError "missing window call")
  let some refused := loop.exits.find? (fun k => k.edge == .from site .refusal) |
    throw (IO.userError "missing refused edge")
  require (pre.target == refused.target && pre.arguments != refused.arguments)
    "window refusal merged distinct predecessor state"
  let mem : Memory := {regions := #[bytes [3]], owners := 1, held := 1}
  for (width, expected) in [(1,42),(2,17)] do
    let frame := Machine.frame p #[view 0 1, some (.owner 0 #[7]), word 17, word width, word 0]
    let (out, final) ← IO.ofExcept (Machine.exec graph {} 32 frame [] mem)
    let .returned false slots := out | throw (IO.userError "wrong window outcome")
    let .owner 0 cells ← IO.ofExcept (liveAt slots 1) | throw (IO.userError "lost caller owner")
    require ((← IO.ofExcept (readArg slots (.reg 2))) == expected &&
      cells == #[7] && final.held == 1 && final.released.isEmpty) "wrong refusal frame"

private def checkCyclicHomes : IO Unit := do
  let graph ← IO.ofExcept (Vive.Compiler.fromSource "pub proc swap in x:word y:word n:word token:owner ok = err =
  locals tmp:word
head: eq n 0 -> done exchange
exchange:
  set tmp x
  set x y
  set y tmp
  sub n n 1
  jump head
done: return ok
end")
  let p ← IO.ofExcept (graph.entry "swap")
  let some loop := (Loops.discover p).regions[0]? | throw (IO.userError "missing swap loop")
  let some edge := loop.backedges[0]? | throw (IO.userError "missing swap backedge")
  let frame := Machine.frame p #[word 11, word 22, word 1, some (.owner 5 #[9])]
  let before : SSA.Value → Option Reference.Value := fun v => match v with
    | .result _ 2 true => word 0
    | .literal n => some (.word n)
    | _ => v.home?.bind (fun i => frame.slots[i]?.join)
  let installed := edge.restoreHomes before frame.slots
  let (out, mem) ← IO.ofExcept (Machine.exec graph {} 3 {frame with pc := edge.target, slots := installed} [] {})
  let .returned true result := out | throw (IO.userError "failed cyclic continuation")
  let .owner 5 words ← IO.ofExcept (liveAt result 3) | throw (IO.userError "copied an owning place")
  require ((← IO.ofExcept (readArg result (.reg 0))) == 22 &&
    (← IO.ofExcept (readArg result (.reg 1))) == 11 && words == #[9] && mem.released.isEmpty)
    "parallel parameter reconstruction lost a value"

private def planAt (graph : Checked) (p : CheckedProc) (r : Loops.Region) :=
  let effects := EffectPlan.build graph (InputPlan.analyze graph)
  Loops.Lanes.plan? effects p r ((Loops.Definitions.build p effects).facts r)

/-- Allocation attempts and releases are observable even though the temporary
    owner never escapes its callee. Replaying an already executed callee would
    duplicate its receipts and change a scheduled allocation refusal. -/
private def checkEffectful (source : String) : IO Unit := do
  let effectful := source.replace "  eq a reject" "  locals held:owner
  owner.new held 1 else refused
  drop held
  eq a reject"
  let graph ← IO.ofExcept (Vive.Compiler.fromSource effectful)
  let p ← IO.ofExcept (graph.entry "combine")
  let some r := (Loops.discover p).regions[0]? | throw (IO.userError "missing effectful sum loop")
  require ((planAt graph p r).isNone) "speculated an allocating mapper"
  let slots : Slots := #[view 0 4, view 1 4, view 2 4, word 0, word 0, word 0, word 4, word 99]
  let mem : Memory := {regions := #[bytes [1,2,3,4], bytes [4,5,6,7], bytes [173,173,173,173]]}
  let (out, final) ← IO.ofExcept (Machine.exec graph {denyAttempt := some 2} 100
    (Machine.frame p slots) [] mem)
  let .returned false frame := out | throw (IO.userError "missed allocation refusal")
  require ((← IO.ofExcept (readArg frame (.reg 5))) == 2 && final.attempts == 3 &&
    final.released == #[0,1] && final.held == 0 &&
    final.regions[2]!.data == #[5,7,173,173]) "effectful mapper changed its checked prefix or receipts"
  let faulting := effectful.replace "  drop held\n  eq a reject" "  eq a reject -> abort release
abort:
  fault
release:
  drop held
  eq a reject"
  let graph ← IO.ofExcept (Vive.Compiler.fromSource faulting)
  let p ← IO.ofExcept (graph.entry "combine")
  let some r := (Loops.discover p).regions[0]? | throw (IO.userError "missing faulting loop")
  require ((planAt graph p r).isNone) "speculated a faulting callee"
  let mem := {mem with regions := mem.regions.set! 0 (bytes [1,2,99,4])}
  let (out, final) ← IO.ofExcept (Machine.exec graph {} 100 (Machine.frame p slots) [] mem)
  let .fault _ := out | throw (IO.userError "lost exceptional cleanup")
  require (final.attempts == 3 && final.released == #[0,1,2] && final.held == 0 &&
    final.regions[2]!.data == #[5,7,173,173]) "fault unwinding changed prefix writes or release order"

/-- A marker can be legal on one arm of a mapper and refuse on the other.
    Check lane preparation directly so a scalar restart cannot mask a lost fast path. -/
private def checkConditionalMarker (source : String) : IO Unit := do
  let source := source.replace "  eq a reject" "  lt a 128 -> check_marker add_values
check_marker: eq a reject"
  let graph ← IO.ofExcept (Vive.Compiler.fromSource source)
  let p ← IO.ofExcept (graph.entry "combine")
  let some r := (Loops.discover p).regions[0]? | throw (IO.userError "missing conditional sum loop")
  let some plan := planAt graph p r | throw (IO.userError "lost conditional lane mapper")
  for marker in [99,200] do
    let slots : Slots := #[view 0 1, view 1 1, view 2 1, word 0, word 0, word 0, word 1, word marker]
    let mem : Memory := {regions := #[bytes [marker], bytes [0], bytes [173]]}
    let prepared := plan.body.prepare? (atLane plan (Machine.frame p slots) mem 0)
    require (prepared.isSome == (marker ≥ 128)) "lane acceptance ignored which arm tested the marker"

private def checkNested (source : String) : IO Unit := do
  let nested := source.replace "proc sum_unless" "proc sum_leaf" ++ "
proc sum_unless in a:word b:word reject:word value?:word ok = value err =
  call sum_leaf a b reject value ?
  return ok
end
"
  let graph ← IO.ofExcept (Vive.Compiler.fromSource nested)
  let p ← IO.ofExcept (graph.entry "combine")
  let some r := (Loops.discover p).regions[0]? | throw (IO.userError "missing wrapped sum loop")
  let some plan := planAt graph p r | throw (IO.userError "lost a pure nested mapper")
  for bad in [0,17,33] do
    for marker in [false,true] do checkSum graph p plan 33 bad marker false
  checkEffectful nested
  let recursive := nested.replace "  add value a b" "  call sum_leaf a b reject value ?"
  let graph ← IO.ofExcept (Vive.Compiler.fromSource recursive)
  let p ← IO.ofExcept (graph.entry "combine")
  let some r := (Loops.discover p).regions[0]? | throw (IO.userError "missing recursive sum loop")
  require ((planAt graph p r).isNone) "speculated a divergent nested mapper"

def LoopPlanCases.reference (path : String) : IO Unit := do
  -- The archived input also runs on the original byte-lane compilers.
  let text ← IO.FS.readFile path
  let source := ((text.replace "import storage\n" "").replace "\nproc " "\npub proc ").replace "private proc " "proc "
  let program ← IO.ofExcept (Vive.Compiler.fromSource source)
  let p ← IO.ofExcept (program.entry "combine")
  let some r := (Loops.discover p).regions[0]? | throw (IO.userError "missing sum loop")
  let some plan := planAt program p r |
    throw (IO.userError "checked sum has no grouped plan")
  for width in [4,16,32] do
    let batch := plan.withBatch width
    let w := batch.groupWidth
    for n in [0,1,w-1,w,w+1,2*w+1] do
      for bad in [0,n/2,n-1,n] do
        for marker in [false,true] do
          for short in [false,true] do checkSum program p batch n bad marker short
  checkWindows
  checkCyclicHomes
  checkEffectful source
  checkNested source
  checkConditionalMarker source
  IO.println "Matched guarded sums at three commit widths, both window refusals, nested mappers and allocating refusal prefixes."
