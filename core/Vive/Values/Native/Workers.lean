import Vive.Values.Parallel
import Vive.Values.CLayout
import Vive.Values.ReferenceHistory
import Vive.Values.RemainingPlan
import Vive.Values.FixedBytePlan
import Vive.Values.Optimize.FixedGroups.Preflight
import Vive.Values.StoredWordPlan
import Vive.Values.SignedProductPlan
import Vive.Values.LowWordPlan
import Vive.Values.WordDemand
import Vive.Values.StripLoop
import Vive.Values.WordNarrow
import Vive.Values.CallBounds.Plan
import Vive.Values.CursorBounds
import Vive.Values.Optimize.Compaction.Vacancy
import Vive.Values.Optimize.BoundedCopy
import Vive.Values.Optimize.StructuredLoop
import Vive.Std.Sha256
import Vive.Std.Sha1
import Vive.Values.Native.RecordFields
import Vive.Values.Native.Inputs
import Vive.Values.Optimize.FiniteFma

/-! Assemble the plans used to render each specialized worker. -/
namespace Vive.Values.Native

structure FoldSymbols where
  products : String
  lane : String

structure BlockSymbols where
  attempt : String
  block : String

structure Sha256Plan extends BlockSymbols where
  constants : Array UInt64
  table : String

structure Emitter where
  layout : Layout
  names : List String
  faulty : List String
  fpEnvironment : Bool := false
  admittedByteLoans : Bool := false
  proc : CheckedProc
  argumentCount : Nat := proc.decl.args.length
  valueInputs : List Nat := []
  inputsByName : InputPlan := {}
  finiteCaller : Option FiniteFma.Caller := none
  finiteRow : Option FiniteFma.Row := none
  narrowWords : List Nat := []
  lowWords : List Nat := []
  recordFields : List RecordFields.Plan := []
  discardedDivResults : List Nat := []
  strips : List (StripLoop.Loop proc) := []
  boundedCopies : List (BoundedCopy.Site proc) := []
  structuredLoops : List (StructuredLoop.Loop proc) := []
  sha1 : Option BlockSymbols := none
  sha256 : Option Sha256Plan := none
  blockStreams : List (Nat × Sha256Plan) := []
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

def Emitter.plan (p : Checked) (layout : Layout) (names faulty : List String)
    (fpEnvironment admittedByteLoans : Bool) (workers : List CallBounds.Worker) (inputsByName : InputPlan) : List Emitter :=
  let direct := CallBounds.directCalls workers
  let foreigns := p.procs.filterMap (·.decl.foreignSymbol)
  let helper := fun suffix => Id.run do
    let mut name := layout.namePrefix ++ suffix
    for _ in foreigns do
      if !foreigns.contains name then break
      name := name ++ "_"
    return name
  let copySymbol := helper "copy_bounded"
  let foldSymbols := Thunk.mk fun _ => FoldSymbols.mk (helper "fold_products") (helper "fold_lane")
  let finite := if fpEnvironment && admittedByteLoans then FiniteFma.build p inputsByName else {}
  let eligible := finite.rows.filter fun row => workers.any fun w =>
    w.proc.decl.name == row.name && w.ranges.guarded.isEmpty && w.stores.isNone &&
    !faulty.contains row.name
  let emitters := workers.map fun w =>
    let wordLoads := WordCircuit.initialWordLoads w.proc
    let narrow := WordNarrow.select p w.proc
    let cursors := CursorBounds.select w.proc
    let groups := FixedGroups.Preflight.analyze w.proc
    let arity := (!narrow.isEmpty || !cursors.isEmpty || !groups.isEmpty) && Reference.incomingArity p w.proc
    let joined := Parallel.hasGate w.proc
    let low := if joined then [] else LowWord.select w.proc
    let storedWords := StoredWord.analyze w.proc
    let storage := if joined then low else
      (WordDemand.analyze w.proc storedWords).elim low fun c =>
        if low.all (WordDemand.narrow c.mask) then c.locals else low
    let caller := (finite.callers.find? (·.name == w.proc.decl.name)).bind fun c =>
      let calls := c.calls.filter fun (_,name) => eligible.any (·.name == name)
      if calls.isEmpty then none else some { c with calls }
    ({ layout, names, faulty, fpEnvironment, admittedByteLoans, inputsByName, proc := w.proc,
       finiteCaller := caller, finiteRow := eligible.find? (·.name == w.proc.decl.name),
       valueInputs := inputsByName[w.proc.decl.name]?.getD [], remaining := Remaining.analyze w.proc,
       fixedBytes := FixedBytes.analyze w.proc, fixedGroups := if arity then groups else [],
       storedWords,
       signedProducts := SignedProduct.analyze w.proc, ranges := w.ranges, stores := w.stores,
       direct := direct.getD w.proc.decl.name [],
       narrowWords := if arity then narrow else [],
       lowWords := storage, recordFields := if joined then [] else RecordFields.plans p w.proc low,
       strips := StripLoop.select w.proc low,
       boundedCopies := BoundedCopy.select w.proc, copySymbol, foldSymbols,
       structuredLoops := if joined then [] else StructuredLoop.select w.proc,
       sha1 := if Vive.Std.Sha1.isCompression p w.proc wordLoads then
         some ⟨helper "sha1_try", helper "sha1_block"⟩ else none,
       sha256 := (Vive.Std.Sha256.find? p w.proc wordLoads).map fun constants =>
         {attempt := helper "sha256_try", block := helper "sha256_block", constants,
          table := helper ("sha256_k_" ++ toString (names.idxOf w.proc.decl.name))},
       cursors := if arity then cursors else [],
       vacancies := CursorVacancy.select w.proc } : Emitter)
  let blocks := emitters.filterMap fun e => e.sha256.map (e.proc.decl.name, ·)
  if blocks.isEmpty then emitters else emitters.map fun e =>
    if e.boundedCopies.isEmpty then e else
      let streams := e.boundedCopies.filterMap fun site => do
        let callee ← Vive.Std.Sha256.streamCallee? site
        let plan ← blocks.lookup callee
        return (site.head,plan)
      { e with blockStreams := streams }

end Vive.Values.Native
