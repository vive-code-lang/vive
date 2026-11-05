import Vive.Core.Native.Module
import Vive.Core.Native.RecordFields.Transfer
import Vive.Core.Optimize.FiniteFma

/-! Inputs used to render a specialized C worker. -/
namespace Vive.Core.Native

structure Emitter extends Optimizer.Procedure, Module where
  argumentCount : Nat := proc.decl.args.length
  /-- Leaf slots share the physical storage of their containing product. -/
  fieldHomes : Std.HashMap Nat (Nat × List Nat) := Id.run do
    unless proc.decl.locals.any (·.placeHome.isSome) do return {}
    let addresses := Slot.addresses proc.decl.slots.toArray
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
  valueInputs : List Nat := []
  finiteCaller : Option FiniteFma.Caller := none
  finiteRow : Option FiniteFma.Row := none
  recordFields : List RecordFields.Plan := []
  discardedDivResults : List Nat := []
  copySymbol : String := layout.namePrefix ++ "copy_bounded"
  direct : List Nat := []

def Emitter.banked (e : Emitter) := e.frames.banked e.proc.decl.name

/-- Each worker is rendered with the module that selected its ABI. -/
structure Lowering extends Module where
  emitters : List Emitter

end Vive.Core.Native
