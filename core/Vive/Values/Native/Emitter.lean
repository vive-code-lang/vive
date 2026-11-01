import Vive.Values.CLayout.Types
import Vive.Values.Remaining.Certificate
import Vive.Values.FixedBytePlan
import Vive.Values.Optimize.FixedGroups.Preflight
import Vive.Values.StoredWordPlan
import Vive.Values.SignedProductPlan
import Vive.Values.StripLoop
import Vive.Values.ConservedBounds
import Vive.Values.CursorBounds
import Vive.Values.Optimize.Compaction.Vacancy
import Vive.Values.Optimize.BoundedCopy
import Vive.Values.Optimize.StructuredLoop.Plan
import Vive.Std.WordBlocks
import Vive.Values.Native.RecordFields.Transfer
import Vive.Values.Native.InputPlan
import Vive.Values.Native.Frames
import Vive.Values.Native.WordFlow
import Vive.Values.Optimize.FiniteFma

/-! Inputs used to render a specialized C worker. -/
namespace Vive.Values.Native

structure FoldSymbols where
  products : String
  lane : String

structure Emitter where
  layout : Layout
  frames : Frames := {}
  flow : WordFlow.Facts := {}
  names : List String
  faulty : List String
  fpEnvironment : Bool := false
  admittedByteLoans : Bool := false
  countedWordMap : Bool := false
  guardWordMapCapture : Bool := false
  narrowWordExtrema : Bool := false
  proc : CheckedProc
  argumentCount : Nat := proc.decl.args.length
  /-- A capture names the same immutable descriptor as its incoming argument. -/
  sharedInputs : List (Nat × Nat) := proc.decl.locals.zipIdx.filterMap fun (s,j) =>
    match s.byteSource with
    | some (.input src) => some (argumentCount + j, src)
    | _ => none
  valueInputs : List Nat := []
  /-- Additional by-value slots for a separately outlined checked fallback. -/
  checkedInputs : Option (List Nat) := none
  inputsByName : InputPlan := {}
  inlineCalls : List Nat := []
  finiteCaller : Option FiniteFma.Caller := none
  finiteRow : Option FiniteFma.Row := none
  narrowWords : List Nat := []
  lowWords : List Nat := []
  recordFields : List RecordFields.Plan := []
  discardedDivResults : List Nat := []
  strips : List (StripLoop.Loop proc) := []
  boundedCopies : List (BoundedCopy.Site proc) := []
  structuredLoops : List (StructuredLoop.Loop proc) := []
  wordBlock : Option Vive.Std.WordBlocks.Plan := none
  blockStreams : List (Nat × Vive.Std.WordBlocks.StreamPlan) := []
  copySymbol : String := layout.namePrefix ++ "copy_bounded"
  foldSymbols : Thunk FoldSymbols := Thunk.mk fun _ =>
    ⟨layout.namePrefix ++ "fold_products",layout.namePrefix ++ "fold_lane"⟩
  remaining : Remaining.Plan proc := []
  fixedBytes : FixedBytes.Plan proc := []
  fixedGroups : List (FixedGroups.Preflight.Field proc) := []
  storedWords : StoredWord.Plan proc := none
  signedProducts : SignedProduct.Plan proc := none
  direct : List Nat := []
  ranges : Range.Plan proc
  stores : Option (Conserved.Plan proc) := none
  cursors : CursorBounds.Plan proc := []
  vacancies : CursorVacancy.Plan proc := []

def Emitter.banked (e : Emitter) := e.frames.banked e.proc.decl.name

end Vive.Values.Native
