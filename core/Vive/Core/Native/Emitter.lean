import Vive.Core.Native.Module
import Vive.Core.Native.BlockPlan
import Vive.Core.Native.RecordFields.Transfer
import Vive.Core.Optimize.FiniteFma

/-! Inputs used to render a specialized C worker. -/
namespace Vive.Core.Native

structure FoldSymbols where
  products : String
  lane : String

structure Emitter extends Optimizer.Procedure, Module where
  argumentCount : Nat := proc.decl.args.length
  /-- A capture names the same immutable descriptor as its incoming argument. -/
  sharedInputs : List (Nat × Nat) := proc.decl.locals.zipIdx.filterMap fun (s,j) =>
    match s.byteSource with
    | some (.input src) => some (argumentCount + j, src)
    | _ => none
  valueInputs : List Nat := []
  finiteCaller : Option FiniteFma.Caller := none
  finiteRow : Option FiniteFma.Row := none
  recordFields : List RecordFields.Plan := []
  discardedDivResults : List Nat := []
  wordBlock : Option Vive.Core.Native.WordBlocks.Plan := none
  blockStreams : List (Nat × Vive.Core.Native.WordBlocks.StreamPlan) := []
  copySymbol : String := layout.namePrefix ++ "copy_bounded"
  foldSymbols : Thunk FoldSymbols := Thunk.mk fun _ =>
    ⟨layout.namePrefix ++ "fold_products",layout.namePrefix ++ "fold_lane"⟩
  direct : List Nat := []

def Emitter.banked (e : Emitter) := e.frames.banked e.proc.decl.name

/-- Each worker is rendered with the module that selected its ABI. -/
structure Lowering extends Module where
  emitters : List Emitter

end Vive.Core.Native
