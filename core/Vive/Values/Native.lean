import Vive.Values.KeyLower
import Vive.Values.CLayout
import Vive.Values.Native.HostABI
import Vive.Values.Native.Inputs
import Vive.Values.Native.WorkerEmission

/-! Prepare checked roots, validate export symbols and assemble C units. -/
namespace Vive.Values
namespace Native

/-- GCC and Clang implement arithmetic right shift for negative signed integers.
    Other targets use the unsigned identity (bits xor sign) / 2^k - sign / 2^k. -/
private def signedHelper (namePrefix : String) (width : WordWidth) : String :=
  let bits := width.bits
  String.intercalate "\n" [
    "static inline uint64_t " ++ signedName namePrefix width ++ "(uint64_t raw, uint64_t amount) {",
    s!"  const unsigned k = (unsigned)(amount & {bits - 1});",
    s!"  const uint{bits}_t bits = (uint{bits}_t)raw;",
    "#if !defined(VV_SIGNED_PORTABLE) && (defined(__clang__) || defined(__GNUC__)) && ((-2 >> 1) == -1)",
    s!"  int{bits}_t value;",
    "  (memcpy)(&value, &bits, sizeof value);",
    "  return (uint64_t)(int64_t)(value >> k);",
    "#else",
    s!"  const uint64_t sign = UINT64_C({(2 ^ (bits - 1) : Nat)});",
    "  return (((uint64_t)bits ^ sign) >> k) - (sign >> k);",
    "#endif",
    "}"]

private def usesGeneratedSymbol (w : CallBounds.Worker) (base symbol : String) : Bool := Id.run do
  if symbol == base then return true
  if (Parallel.gates w.proc).any (fun pc =>
    let name := base ++ "_joined_" ++ toString pc
    symbol == name || symbol == name ++ "_frame") then return true
  if symbol == base ++ "_full" then return w.stores.isSome
  let fast := symbol == base ++ "_range"
  let fallback := symbol == base ++ "_checked"
  return (fast || fallback) && !w.ranges.guarded.isEmpty && (fast || Range.outlinesFallback w.ranges.guards)

/-- Check names after reachable specialization has fixed the generated symbols.
    Reused foreign symbols may vary their ordinary occupancy summary, but their
    C argument shapes must agree. -/
private def checkForeignSymbols (p : Checked) (namePrefix : String) (names : List String) (widths : List WordWidth)
    (exported : String) (workers : List CallBounds.Worker) (fpEnvironment : Bool) : Result (List (String × List Foreign.Param)) := do
  let generated := workers.zip (names.map (procName namePrefix names))
  let mut shapes : List (String × List Foreign.Param) := []
  for proc in p.procs do
    if let some symbol := proc.decl.foreignSymbol then
      if symbol.startsWith "pthread_" && p.procs.any (fun q => Parallel.hasGate q || q.decl.threadSafeForeign) then
        throw s!"foreign C symbol '{symbol}' conflicts with the concurrent POSIX runtime"
      if symbol == exported then
        throw s!"foreign C symbol '{symbol}' conflicts with the public export symbol"
      if fpEnvironment && fpRuntimeSymbol symbol then
        throw s!"foreign C symbol '{symbol}' conflicts with the scalar runtime"
      if ["vv_clz64","vv_ctz64","vv_slots_find","vv_slots_mask"].contains symbol ||
          widths.any (fun width => signedName namePrefix width == symbol) ||
          (symbol.startsWith namePrefix && generated.any fun (w, base) => usesGeneratedSymbol w base symbol) then
        throw s!"foreign C symbol '{symbol}' conflicts with a generated procedure symbol"
      let shape ← proc.decl.args.mapM (fun s => Foreign.checkedParam proc.decl s p.records)
      if let some prior := shapes.lookup symbol then
        unless prior == shape do
          throw s!"foreign C symbol '{symbol}' has incompatible foreign parameter types"
      else
        shapes := (symbol, shape) :: shapes
  return shapes.reverse

/-- Collect the symbol widths and fixed-read policy in the same pass over the
    specialized procedures. Dynamic-only span searches retain their usual ABI code. -/
private def exportUses (p : Checked) : Result (List WordWidth × Bool × Bool) := do
  let mut widths := #[]
  let mut fixedReads := false
  let mut fpEnvironment := false
  for proc in p.procs do
    let mut hasArithmetic := false
    for ins in proc.code do
      match ins with
      | .step (.bin (.ashr width) ..) .. =>
        unless widths.contains width do widths := widths.push width
      | .step (.load _ _ (.lit _)) .. => fixedReads := true
      | .step (.scalar _ op) .. => if op.arithmetic then hasArithmetic := true
      | _ => pure ()
    if hasArithmetic && !fpEnvironment then
      fpEnvironment := (← proc.reachable).any fun
        | (.step (.scalar _ op) .., _) => op.arithmetic
        | _ => false
  return (widths.toList, fixedReads, fpEnvironment)

/-- Shared checked worker emission for the separately admitted owning profile.
    The wrapper supplies its distinct entry-status protocol. -/
def emitOwningWorker (p : Checked) (layout : Layout) (symbol wrapper : String) (inputsByName : InputPlan) : Result String := do
  unless (← p.faultingProcs).isEmpty do throw "owning worker rejects reachable Fault"
  if p.procs.any Parallel.hasGate then throw "owning export requires host cancellation custody for parallel workers"
  if p.procs.any (·.decl.foreignSymbol.isSome) then throw "owning worker rejects foreign leaves"
  let names := p.procs.map (·.decl.name)
  let (widths, _, fpEnvironment) ← exportUses p
  if fpEnvironment then
    throw "owning worker rejects reachable floating arithmetic requiring environment admission"
  let workers := CallBounds.plan p
  discard <| checkForeignSymbols p layout.namePrefix names widths symbol workers fpEnvironment
  let sections ← emitWorkers p layout names [] fpEnvironment workers inputsByName
  return String.intercalate "\n\n"
    (["#include \"own_layout.h\"" ++ (if fpEnvironment then "\n#include \"ieee.h\"" else "")] ++ widths.map (signedHelper layout.namePrefix) ++
     sections ++ [wrapper])

end Native

/-- C definition and reachable provider declarations from a single checked entry. -/
structure RenderedExport where
  symbol : String
  code : String
  providers : List (String × List Foreign.Param)
  fpEnvironment : Bool
  header : Option String := none
  valueSignature : Option Native.HostABI.ValueSignature := none

/-- A length-delimited symbol makes private names distinct even for roots with a common prefix. -/
def embeddedPrefix (symbol : String) : String := s!"vv_local_{symbol.length}_{symbol}_"

inductive ExportPlacement where
  | external
  | embedded (inlineRoot : Bool)

private def renderSpecialized (p : Checked) (proc symbol : String) (trustedModules : List String)
    (placement : ExportPlacement) (tables : PreparedTables := .empty)
    (prepared : LinearByteFold.PreparedKernels := fun _ => none) (byValue := false) : Result RenderedExport := do
  checkForeignOrigins p trustedModules
  let (embedded, inlineRoot) := match placement with
    | .external => (false, none)
    | .embedded requested => (true, if requested then some proc else none)
  let decl ← Native.lookupProc p proc
  let names := p.procs.map (·.decl.name)
  let (widths, fixedReads, fpEnvironment) ← Native.exportUses p
  let workers := CallBounds.plan p
  let namePrefix := if embedded then embeddedPrefix symbol else "vv_"
  let providers ← Native.checkForeignSymbols p namePrefix names widths symbol workers fpEnvironment
  let faulty ← p.faultingProcs
  let layout ← Native.Layout.make p (p.procs.flatMap (·.decl.slots.map (·.ty)))
  let layout := { layout with namePrefix }
  let inputsByName := Native.inputPlan p
  let concurrent := p.procs.any fun q => Parallel.hasGate q || q.decl.threadSafeForeign
  let wrapper ← Native.HostABI.exportWrapper layout decl symbol (Native.procName namePrefix names proc)
    (faulty.contains proc) fixedReads fpEnvironment (inputsByName[proc]?.getD []) concurrent embedded byValue
  let types ← layout.emit p
  let sections ← Native.renderWorkers p layout names faulty fpEnvironment workers inputsByName inlineRoot
    true (tables.words p) prepared
  let header := if embedded then [] else [Native.exportHeader fpEnvironment]
  let header := if concurrent then header ++ ["#include <pthread.h>"] else header
  let foreigns := if embedded then [] else providers.map fun (name, byValue) => Native.foreignPrototype name byValue
  let code := String.intercalate "\n\n"
    (header ++ [types] ++ widths.map (Native.signedHelper namePrefix) ++
     (if foreigns.isEmpty then [] else [String.intercalate "\n" foreigns]) ++
     sections ++ [wrapper.code]) ++ "\n"
  return { symbol, code, providers, fpEnvironment, header := wrapper.header, valueSignature := wrapper.valueSignature }

/-- Render one checked root with its own foreign grants. Embedded roots give their
    wrapper internal linkage and qualify all file-scope private identifiers. -/
def renderExport (p : Checked) (proc symbol : String) (trustedModules : List String)
    (placement : ExportPlacement) : Result RenderedExport := do
  renderSpecialized (← lowerKeys p proc) proc symbol trustedModules placement

/-- Check a source once and retain that origin for its subsequent exports. -/
def prepareSourceExports (p : Program) (trusted : List String) (shareTables := false) (valueRoots : List String := []) :
    Result (String → String → ExportPlacement → Result RenderedExport) := do
  let (lower, tables) ← withSourceLowering p (multipleEntries := shareTables) fun source lower =>
    (lower, if shareTables then PreparedTables.ofSource source lower else .empty)
  let prepared := tables.mapSuccess LinearByteFold.Analysis.ofWords
  return fun proc symbol placement => do
    renderSpecialized (← lower proc) proc symbol trusted placement tables prepared.find? (valueRoots.contains symbol)

def emitExport (p : Checked) (proc symbol : String) (trustedModules : List String := []) : Result String := do
  return (← renderExport p proc symbol trustedModules .external).code

/-- Successful native export authorizes every foreign leaf in the reachable
    specialization by the leaf's own module identity. The host supplies the
    module identities for programmatic inputs and the foreign ABI itself. -/
theorem renderExport_foreign_origin {p specialized : Checked} {proc symbol : String} {placement : ExportPlacement} {unit : RenderedExport}
    {trusted : List String} (lowered : lowerKeys p proc = .ok specialized)
    (emitted : renderExport p proc symbol trusted placement = .ok unit) {leaf : CheckedProc}
    (reachable : leaf ∈ specialized.procs) {name : String} (binding : leaf.decl.foreignSymbol = some name) :
    leaf.decl.origin ∈ trusted := by
  cases grant : checkForeignOrigins specialized trusted with
  | error message =>
    unfold renderExport at emitted
    rw [lowered] at emitted
    change (checkForeignOrigins specialized trusted >>= _) = .ok unit at emitted
    rw [grant] at emitted
    cases emitted
  | ok value =>
    cases value
    exact (checkForeignOrigins_iff specialized trusted).mp grant leaf reachable name binding

theorem emitExport_foreign_origin {p specialized : Checked} {proc symbol code : String}
    {trusted : List String} (lowered : lowerKeys p proc = .ok specialized)
    (emitted : emitExport p proc symbol trusted = .ok code) {leaf : CheckedProc}
    (reachable : leaf ∈ specialized.procs) {name : String} (binding : leaf.decl.foreignSymbol = some name) :
    leaf.decl.origin ∈ trusted := by
  cases h : renderExport p proc symbol trusted .external with
  | error message =>
    unfold emitExport at emitted
    rw [h] at emitted
    change (Except.error message : Result String) = .ok code at emitted
    cases emitted
  | ok unit => exact renderExport_foreign_origin lowered h reachable binding

end Vive.Values
