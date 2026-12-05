import Vive.Core.SSA.FloatFacts
import Vive.Core.Optimize.RecordFields.Exchange
import Vive.Core.Optimize.ZeroConstruction
import Vive.Core.Native.Module
import Vive.Core.Optimize.Workers

/-! Inputs used to render a specialized C worker. -/
namespace Vive.Core.Native

structure Emitter extends Optimizer.Workers.Frame, Module where
  unchangedFields : Thunk (Std.HashMap Nat (Std.HashSet Nat)) := Thunk.mk fun _ =>
    RecordFields.exchanges proc
  domainRoots : Thunk (Std.HashSet Nat) := Thunk.mk fun _ => SSA.FloatFacts.roots proc.graph
  zeroConstructions : Thunk (Std.HashSet Nat) := Thunk.mk fun _ => ZeroConstruction.sites proc
  slots : Array Slot := proc.decl.slots.toArray
  argumentCount : Nat := proc.decl.args.length
  /-- The saved-slot closure connects both sides of every move and call. -/
  savedBanks : Std.HashSet Nat :=
    if banked then .ofList (frames.saved.getD proc.decl.name []) else {}
  /-- Leaf slots share the physical storage of their containing product. -/
  fieldHomes : Std.HashMap Nat (Nat × List Nat) := Id.run do
    unless proc.decl.locals.any (·.placeHome.isSome) do return {}
    let addresses := Slot.addresses slots
    let mut homes := {}
    for (s,i) in proc.decl.locals.zipIdx argumentCount do
      if s.placeHome.isSome then homes := homes.insert i addresses[i]!
    return homes
  /-- Fresh results take shape in a private home and publish on their declared exit. -/
  placeResults : List Nat := proc.decl.args.zipIdx.filterMap fun (s,i) =>
    if !s.live && fieldHomes.toList.any (·.2.1 == i) then some i else none
  /-- A capture names the same immutable descriptor as its incoming argument. -/
  sharedInputs : List (Nat × Nat) := proc.decl.locals.zipIdx.filterMap fun (s,j) =>
    match s.byteSource with
    | some (.input src) => some (argumentCount + j, src)
    | _ => none
  /-- Library kernels bottom out in primitive operations and the source loop. -/
  libraryScans : Bool := true
  discardedDivResults : List Nat := []
  copySymbol : String := layout.namePrefix ++ "copy_bounded"

/-- Each worker is rendered with the module that selected its ABI. -/
structure Lowering extends Module where
  workerFrames : List Optimizer.Workers.Frame
  copySymbol : String := toModule.helperSymbols "copy_bounded"
  libraryScans : Bool := true

/-- An aggregate built in a private local and immediately moved to a
    vacant result can use the result's physical home. The move still
    transfers custody and exchanges the independent slot banks. -/
private def Emitter.constructorHomes (e : Emitter) : Std.HashMap Nat (Nat × List Nat) := Id.run do
  let mut homes := e.fieldHomes
  if e.debugInfo.any (·.stepping) then return homes
  unless e.proc.decl.args.any (fun s => !s.live && (s.ty matches .named .. | .array ..)) do return homes
  let mut candidates := #[]
  for ins in e.proc.code do
    let .step op next _ := ins | continue
    let some (tmp,fields) := (match op with
      | .inject i _ fs | .pack i fs => some (i,fs)
      | _ => none) | continue
    let some (.step (.move src dst) ..) := e.proc.code[next]? | continue
    unless src == tmp && tmp ≥ e.argumentCount && dst < e.argumentCount &&
      !e.slots[tmp]!.live && !e.slots[dst]!.live && e.slots[tmp]!.ty == e.slots[dst]!.ty &&
      !fields.contains dst do continue
    candidates := candidates.push (tmp,dst)
  if candidates.isEmpty then return homes
  let mut shared : Std.HashSet Nat := {}
  for (field,(root,_)) in homes do shared := (shared.insert root).insert field
  for plan in e.recordFields do shared := (shared.insert plan.root).insertMany plan.fields
  let mut uses := Array.replicate e.slots.size 0
  for ins in e.proc.code do
    let .step op .. := ins | continue
    -- These operations can access frame slots outside the operand fold.
    if op matches .bank _ | .protocol _ | .choice | .joinStart then return homes
    uses := op.foldOperands uses (fun ns _ i => ns.modify i (· + 1)) fun ns a =>
      match a with | .reg i => ns.modify i (· + 1) | .lit _ => ns
  for (tmp,dst) in candidates do
    if uses[tmp]! == 2 && !shared.contains tmp && !shared.contains dst then
      homes := homes.insert tmp (dst,[])
  return homes

def Lowering.emitter (l : Lowering) (frame : Optimizer.Workers.Frame) : Emitter :=
  let e : Emitter := {toModule := l.toModule, toFrame := frame, libraryScans := l.libraryScans, copySymbol := l.copySymbol}
  {e with fieldHomes := e.constructorHomes}

end Vive.Core.Native
