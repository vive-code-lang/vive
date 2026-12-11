-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.Lines
import Vive.Core.ExclusiveSlices.AdapterBody
import Vive.Core.IR.ResidentCall

/-! An edit lends a resident to a checked handler. Both handler exits
    put the item back. A refused acquisition restores any parked owner
    before disposing the inputs missing from the handler's refusal mask. -/
namespace Vive.Core.ExclusiveSlices
open AdapterBody

private def ownerSlots (n : Names) (ty : Ty) : EditOwner → List Slot
  | .array count | .ownedArray count => [liveSlot n.root (.array count ty)]
  | .buffer => [liveSlot n.root (.buf ty)]
  | .view => [liveSlot n.root (.view true ty)]
  | .slots => [liveSlot n.root (.slots ty)]
  | .cell => [liveSlot n.root (.cell ty)]
  | .child => [liveSlot n.root (.buf ty), liveSlot n.first .word, liveSlot n.count .word]

private structure Access where
  locals : List Slot := []
  acquire : List Step
  release : String → List Step
  callLabel? : Option String := none
  restore? : Option Step := none

private def access (n : Names) (item : Slot) (separate : Bool) (kind : EditOwner) : Access :=
  let cur := n.root ++ "_cursor"
  let keep := fun side => "keep_" ++ side
  match kind with
  | .ownedArray count =>
    -- Park the prefix and take the final resident. For an interior edit,
    -- exchange the selected item with the last one before and after the call.
    let select := op "prefix.exchange" cur [n.cut,item.name]
    let put := op "prefix.put" cur [item.name]
    let close := op "array.close" n.root [cur]
    { locals := [{name := cur, ty := .arrayPrefix count item.ty}]
      acquire := [(op "lt" n.cut [toString count]).otherwise n.refusal, op "array.open" cur [n.root],
        (op "prefix.take" cur [item.name]).otherwise (if separate then "restore" else "close_no"),
        select.otherwise "invoke"]
      callLabel? := some "invoke"
      release := fun side =>
        let label := "put_" ++ side
        [(select.otherwise label).named (keep side), put.retry label, close.retry ("close_" ++ side)]
      restore? := if separate then some close else none }
  | .array _ =>
    let loan := n.root ++ "_item"
    { locals := [{name := loan, ty := .ref item.ty}]
      acquire := [(op "array.get" loan [n.root,n.cut]).otherwise n.refusal, op "dup" item.name [loan], op "drop" loan]
      release := fun side => [(op "array.exchange" n.root [n.cut,item.name]).retry (keep side), op "clear" item.name] }
  | .view =>
    -- View writes preserve padding in the byte-backed object.
    { acquire := [(op "view.read" item.name [n.root,n.cut]).otherwise n.refusal]
      release := fun side => [(op "view.write" n.root [n.cut,item.name]).retry (keep side), op "drop" item.name] }
  | .cell =>
    let finish := op "cell.from_buffer" n.root [cur]
    { locals := [{name := cur, ty := .buf item.ty}]
      acquire := [(op "lt" n.cut ["1"]).otherwise n.refusal, op "buffer.from_cell" cur [n.root],
        (op "buffer.take" cur [item.name]).otherwise (if separate then "restore" else "finish_no")]
      release := fun side => [(op "buffer.put" cur [item.name]).retry (keep side), finish.retry ("finish_" ++ side)]
      restore? := if separate then some finish else none }
  | .slots =>
    { acquire := [(op "slots.take" n.root [n.cut,item.name]).otherwise n.refusal]
      release := fun side => [(op "slots.put" n.root [n.cut,item.name]).retry (keep side)] }
  | .buffer | .child =>
    let pos := n.root ++ "_position"
    let (bounds,address) := if kind == .buffer then
        ([op "buffer.len" pos [n.root], (op "lt" n.cut [pos]).otherwise n.refusal], n.cut)
      else ([(op "lt" n.cut [n.count]).otherwise n.refusal, op "add" pos [n.first,n.cut]], pos)
    let close := op "compact.close" n.root [cur]
    { locals := [{name := pos, ty := .word}, {name := cur, ty := .compact item.ty}]
      acquire := bounds ++ [(op "compact.open" cur [n.root,address]).otherwise n.refusal,
        (op "compact.next" cur [item.name]).otherwise "restore"]
      release := fun side => [(op "compact.keep" cur [item.name]).retry (keep side), close.retry ("close_" ++ side)]
      restore? := some close }

/-- The handler settles its own inputs. Only an early refusal can still
    own those inputs. Share the final refusal when no cleanup separates it
    from the end of the handler's refusal path. -/
private def Access.body (a : Access) (n : Names) (target : String) (args : List String)
    (drops : List Step) : AdapterBody :=
  let fail := op "return" "err"
  let early := (drops ++ [fail]).modify 0 (·.named n.refusal)
  let tail := match a.restore? with
    | some restore => fail :: restore.retry "restore" :: early
    | none => if drops.isEmpty then early else fail :: early
  {before := a.acquire, target, args, edge := .branch "keep_yes" "keep_no", callLabel? := a.callLabel?,
   after := a.release "yes" ++ [op "return" "ok"] ++ a.release "no" ++ tail}

def residentWrapper (n : Names) (sourceName name : String) (d : Proc)
    (kind : EditOwner) (item : Slot) (extra : List Slot) : Wrapper × Option ResidentCall :=
  let owner := ownerSlots n item.ty kind
  let fixed := owner ++ [liveSlot n.cut .word]
  let args := fixed ++ extra
  let refused := Std.HashSet.ofList d.no
  let exits := fun (mask : Std.HashSet String) =>
    fixed.map (·.name) ++ (extra.filter fun s => mask.contains s.name).map (·.name)
  let drops := extra.reverse.filterMap fun s =>
    if s.live && !refused.contains s.name then some (op "drop" s.name) else none
  let a := access n item (!drops.isEmpty) kind
  -- The original handler checks the moved resident. Rebase all requests
  -- on extra inputs onto the slots that follow the physical owner.
  let inputs := {d with requiredReadOnly := d.requiredReadOnly.filter (· != 0)}
  let worker : Wrapper := {
    name, args, requiredReadOnly := inputs.requiredReadOnlyFor args,
    locals := a.locals ++ [{item with live := false}],
    yes := exits (Std.HashSet.ofList d.yes), no := exits refused,
    code := a.body n sourceName (d.args.map (·.name)) drops,
    windows := if kind == .child then [⟨1,2⟩] else if kind == .buffer then [] else d.childWindows}
  let call : ResidentCall := {
    target := sourceName, root := 0, window := if kind == .child then some (1,2) else none, index := owner.length
    stateArgs := List.range' (owner.length+1) extra.length }
  (worker, if kind == .view then none else some call)

def editWorker (n : Names) (sourceName name : String) (d : Proc) (kind : EditOwner) : Result (Proc × Option ResidentCall) := do
  let item :: extra := d.args | throw "edit.call requires a resident parameter"
  unless d.nativeLeaf.isNone && !d.isMethod && (children d).isEmpty do
    throw "edit.call requires an ordinary checked resident procedure"
  let refusal := Std.HashSet.ofList d.no
  unless item.live && d.yes.contains item.name && refusal.contains item.name &&
      extra.all (fun a => a.live || !refusal.contains a.name) do
    throw "edit.call must retain the resident on both exits and add no outputs on refusal"
  let adapter := residentWrapper n sourceName name d kind item extra
  return (adapter.1.install d, adapter.2)

end Vive.Core.ExclusiveSlices
