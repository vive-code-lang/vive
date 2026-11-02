import Vive.Core.CLayout.Types
import Vive.Std.WordBlocks
import Vive.Core.Native.RecordFields.Transfer
import Vive.Core.Optimize.Inputs
import Vive.Core.Native.Frames
import Vive.Core.Optimize.FiniteFma

/-! Inputs used to render a specialized C worker. -/
namespace Vive.Core.Native

structure FoldSymbols where
  products : String
  lane : String

structure Emitter extends Optimizer.Procedure where
  layout : Layout
  frames : Frames := {}
  names : List String
  faulty : List String
  fpEnvironment : Bool := false
  admittedByteLoans : Bool := false
  argumentCount : Nat := proc.decl.args.length
  /-- A capture names the same immutable descriptor as its incoming argument. -/
  sharedInputs : List (Nat × Nat) := proc.decl.locals.zipIdx.filterMap fun (s,j) =>
    match s.byteSource with
    | some (.input src) => some (argumentCount + j, src)
    | _ => none
  valueInputs : List Nat := []
  inputsByName : InputPlan := {}
  finiteCaller : Option FiniteFma.Caller := none
  finiteRow : Option FiniteFma.Row := none
  recordFields : List RecordFields.Plan := []
  discardedDivResults : List Nat := []
  wordBlock : Option Vive.Std.WordBlocks.Plan := none
  blockStreams : List (Nat × Vive.Std.WordBlocks.StreamPlan) := []
  copySymbol : String := layout.namePrefix ++ "copy_bounded"
  foldSymbols : Thunk FoldSymbols := Thunk.mk fun _ =>
    ⟨layout.namePrefix ++ "fold_products",layout.namePrefix ++ "fold_lane"⟩
  direct : List Nat := []

def Emitter.banked (e : Emitter) := e.frames.banked e.proc.decl.name

end Vive.Core.Native
