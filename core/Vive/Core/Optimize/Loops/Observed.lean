-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Patterns
import Vive.Core.Optimize.Loops.Select
import Vive.Core.Optimize.Loops.Sites
import Vive.Core.Optimize.ReadWindows
import Vive.Core.Optimize.RecordValidation

/-! Qualify loop exits against the words that the calling convention publishes. -/
namespace Vive.Core.Loops.Observed

inductive Predicate where
  | scan (plan : BytePredicates.Plan) (reject : Nat) (terminal : Bool)
  | prefix (plan : BytePredicates.Plan)

structure Table where
  plan : TableScans.Plan
  terminal : Bool

structure Stride where
  pair : GuardedStrides.Pair
  exit : Option TerminalWords.Exit

structure Reads where
  windows : Array (Option ReadWindows.Plan)
  tables : Std.HashMap Nat Table
  strides : Std.HashMap Nat Stride
  predicates : Std.HashMap Nat Predicate
  validation : Std.HashMap Nat RecordValidation.Plan

def records (outputs : Optimizer.FrameOutputs) (p : CheckedProc) (info : Info p) :=
  if !p.decl.slots.any (·.ty == .bytes) then {} else
    Std.HashMap.ofList <| info.cyclicPCs.toList.filterMap fun pc =>
      (RecordValidation.find? p outputs.results pc).map fun plan => (pc, plan)

/-- A fitted record shortcut removes complete visits to the source body.
    The setup includes the fitted span and, where observable, one replay. -/
def recordOffers (info : Info p) (validation : Std.HashMap Nat RecordValidation.Plan)
    (target : Target) : Array Offer := Id.run do
  let mut offers := #[]
  for (pc,r) in validation do
    let members := info.membersAt pc
    let replay := if r.action.total then 0 else members.size
    let cost : Cost := {scalar := Work.region p members, entry := {branches := 1, calls := 1},
                        recovery := {arithmetic := replay}, addedInstructions := replay}
    offers := offers.push ⟨pc,.record,members,[target],cost,0⟩
  return offers

/-- A lookup can be shared by its callers only when the checked accessor's
    complete writeback consists of the looked-up octet. -/
def accessor? (p : CheckedProc) (writebacks : List Nat) : Option WordTable := do
  guard (writebacks == [0])
  return (← TableScans.accessor? p).table

/-- Qualify the selected read shortcuts against the published refusal frame.
    A straight-line window may fuse only sites outside a selected schedule. -/
def reads (p : CheckedProc) (patterns : Optimizer.Patterns p) (outputs : Optimizer.FrameOutputs)
    (selected : Selection) (validation : Std.HashMap Nat RecordValidation.Plan) : Reads := Id.run do
  let refused := outputs.results false
  let chosen := fun pc kind => selected.kindAt? pc == some kind
  let tables := (patterns.tableScans.filter fun pc _ => chosen pc .tableScan).map
    fun _ scan => ⟨scan, scan.terminal p refused⟩
  let predicates := (patterns.predicates.filter fun pc _ => chosen pc .predicate).map
    fun _ plan => match plan.rejections with
      | .one reject => .scan plan reject (plan.terminal p refused reject)
      | .distinct => .prefix plan
  let strides := (patterns.strides.filter fun pc _ => chosen pc .stridePair).map
    fun _ pair => ⟨pair, pair.commonExit p outputs.results⟩
  let windows := ReadWindows.select p refused
  let windows := if selected.chosen.isEmpty then windows else windows.mapIdx fun first window =>
    window.filter fun w => !(List.range' first (w.finish - first)).any selected.covered
  return ⟨windows,tables,strides,predicates,validation.filter fun pc _ => chosen pc .record⟩

end Vive.Core.Loops.Observed
