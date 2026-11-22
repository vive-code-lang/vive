import Vive.Core.SSA.FloatFacts
import Vive.Core.Optimize.RecordFields.Exchange
import Vive.Core.Native.Module
import Vive.Core.Optimize.Workers

/-! Inputs used to render a specialized C worker. -/
namespace Vive.Core.Native

structure Emitter extends Optimizer.Workers.Frame, Module where
  unchangedFields : Thunk (Std.HashMap Nat (Std.HashSet Nat)) := Thunk.mk fun _ =>
    RecordFields.exchanges proc
  domainRoots : Thunk (Std.HashSet Nat) := Thunk.mk fun _ => SSA.FloatFacts.roots proc.graph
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

def Lowering.emitter (l : Lowering) (frame : Optimizer.Workers.Frame) : Emitter :=
  {toModule := l.toModule, toFrame := frame, libraryScans := l.libraryScans, copySymbol := l.copySymbol}

end Vive.Core.Native
