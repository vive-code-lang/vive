import Vive.C.Export
import Vive.C.TranslationUnit
import Vive.Values.KeyLower
import Vive.Values.CLayout
import Vive.Values.Native.HostABI
import Vive.Values.Native.Inputs
import Vive.Values.Native.Lowering
import Vive.Std.Native

/-! Prepare checked roots, validate export symbols and assemble C units. -/
namespace Vive.Values
namespace Native

private def usesGeneratedSymbol (w : Emitter) (base symbol : String) : Bool := Id.run do
  if symbol == base then return true
  if (Parallel.gates w.proc).any (fun pc =>
    let name := base ++ "_joined_" ++ toString pc
    symbol == name || symbol == name ++ "_frame") then return true
  if symbol == base ++ "_body" then return w.frames.privateBanks.contains w.proc.decl.name
  if symbol == base ++ "_finite" then return w.finiteRow.isSome
  if symbol == base ++ "_full" then return w.stores.isSome
  let fast := symbol == base ++ "_range"
  let fallback := symbol == base ++ "_checked"
  return (fast || fallback) && !w.ranges.guarded.isEmpty && (fast || Range.outlinesFallback w.ranges.guards)

/-- Check names after reachable specialization has fixed the generated symbols.
    Reused foreign symbols may vary their ordinary occupancy summary, but their
    C argument shapes must agree. -/
private def checkForeignSymbols (l : Lowering) (exported : String) : Result (List (String × List Foreign.Param)) := do
  let p := l.graph
  let namePrefix := l.layout.namePrefix
  let generated := l.emitters.zip (l.names.map (procName namePrefix l.names))
  let mut shapes : List (String × List Foreign.Param) := []
  for proc in p.procs do
    if let some symbol := proc.decl.foreignSymbol then
      if symbol.startsWith "pthread_" && p.procs.any (fun q => Parallel.hasGate q || q.decl.threadSafeForeign) then
        throw s!"foreign C symbol '{symbol}' conflicts with the concurrent POSIX runtime"
      if symbol == exported then
        throw s!"foreign C symbol '{symbol}' conflicts with the public export symbol"
      if l.ieee && fpRuntimeSymbol symbol then
        throw s!"foreign C symbol '{symbol}' conflicts with the scalar runtime"
      if ["vv_clz64","vv_ctz64","vv_slots_find","vv_slots_mask"].contains symbol ||
          l.widths.any (fun width => C.signedShiftName namePrefix width == symbol) ||
          (symbol.startsWith namePrefix && generated.any fun (w, base) => usesGeneratedSymbol w base symbol) then
        throw s!"foreign C symbol '{symbol}' conflicts with a generated procedure symbol"
      let shape ← proc.decl.args.mapM (fun s => Foreign.checkedParam proc.decl s p.records)
      if let some prior := shapes.lookup symbol then
        unless prior == shape do
          throw s!"foreign C symbol '{symbol}' has incompatible foreign parameter types"
      else
        shapes := (symbol, shape) :: shapes
  return shapes.reverse

/-- Shared checked worker emission for the separately admitted owning profile.
    The wrapper supplies its distinct entry-status protocol. -/
def Lowering.owningUnit (l : Lowering) (symbol wrapper : String) : Result String := do
  let p := l.graph
  Capabilities.checkCallable p
  unless l.faulty.isEmpty do throw "owning worker rejects reachable Fault"
  if p.procs.any Parallel.hasGate then throw "owning export requires host cancellation custody for parallel workers"
  if p.procs.any (·.decl.foreignSymbol.isSome) then throw "owning worker rejects foreign leaves"
  if l.ieee then throw "owning worker rejects reachable floating arithmetic requiring environment admission"
  discard <| checkForeignSymbols l symbol
  let header := (if l.frames.runtime then ["#include \"frame-values.h\""] else []) ++ ["#include \"own_layout.h\""]
  return String.intercalate "\n\n" (header ++ l.widths.map (C.signedHelper l.layout.namePrefix) ++ (← l.definitions) ++ [wrapper])

end Native

/-- A length-delimited symbol makes private names distinct even for roots with a common prefix. -/
def embeddedPrefix (symbol : String) : String := s!"vv_local_{symbol.length}_{symbol}_"

private def renderSpecialized (p : Checked) (proc symbol : String) (trustedModules : List String)
    (placement : C.Placement) (tables : PreparedTables := .empty)
    (prepared : LinearByteFold.PreparedKernels := fun _ => none) (byValue := false) : Result C.Export := do
  checkForeignOrigins p trustedModules
  let (embedded, inlineRoot) := match placement with
    | .external => (false, none)
    | .embedded requested => (true, if requested then some proc else none)
  let decl ← Native.lookupProc p proc
  let namePrefix := if embedded then embeddedPrefix symbol else "vv_"
  let copied := decl.decl.args.head?.any (fun s => s.live && s.ty == .owner)
  let l ← Native.Lowering.prepare p proc namePrefix copied (admittedByteLoans := true)
  if copied then
    let ops := l.graph.procs.flatMap fun q => q.code.toList.filterMap fun
      | .step (.protocol op) .. => some op
      | _ => none
    let libs := Vive.Std.Native.link ⟨0, {}, false, false⟩ ops
    unless libs.linked.isEmpty do throw s!"word-buffer export cannot call library operations ({String.intercalate ", " (libs.linked.map (·.name))})"
  Capabilities.checkCallable l.graph
  let providers ← Native.checkForeignSymbols l symbol
  let concurrent := p.procs.any fun q => Parallel.hasGate q || q.decl.threadSafeForeign
  let wrapper ← Native.HostABI.exportWrapper l.layout decl symbol (Native.procName namePrefix l.names proc)
    (l.faulty.contains proc) l.fixedReads l.ieee (l.inputs[proc]?.getD []) concurrent embedded byValue
    (l.frames.banked proc)
  let workers ← l.render inlineRoot tables prepared
  let header := if embedded then [] else [Native.exportHeader l.ieee]
  let header := (if copied || l.frames.runtime then ["#include \"frame-values.h\""] else []) ++ header
  let header := if concurrent then header ++ ["#include <pthread.h>"] else header
  let foreigns := if embedded then [] else providers.map fun (name, shape) => Native.foreignPrototype name shape
  let unit := {workers with declarations := header ++ workers.declarations ++ foreigns,
                            definitions := workers.definitions ++ [wrapper.code]}
  return { symbol, unit, providers, fpEnvironment := l.ieee, header := wrapper.header, valueSignature := wrapper.valueSignature }

/-- Render one checked root with its own foreign grants. Embedded roots give their
    wrapper internal linkage and qualify all file-scope private identifiers. -/
def renderExport (p : Checked) (proc symbol : String) (trustedModules : List String)
    (placement : C.Placement) : Result C.Export := do
  renderSpecialized (← lowerKeys p proc) proc symbol trustedModules placement

/-- Check a source once and retain that origin for its subsequent exports. -/
def prepareExports (p : Checked) (trusted : List String) (shareTables := false) (valueRoots : List String := []) :
    Result (String → String → C.Placement → Result C.Export) := do
  let (lower, tables) := withCheckedLowering p (multipleEntries := shareTables) fun source lower =>
    (lower, if shareTables then PreparedTables.ofSource source lower else .empty)
  let prepared := tables.mapSuccess LinearByteFold.Analysis.ofWords
  return fun proc symbol placement => do
    renderSpecialized (← lower proc) proc symbol trusted placement tables prepared.find? (valueRoots.contains symbol)

def emitExport (p : Checked) (proc symbol : String) (trustedModules : List String := []) : Result String := do
  return (← renderExport p proc symbol trustedModules .external).code

/-- Successful native export authorizes every foreign leaf in the reachable
    specialization by the leaf's own module identity. The host supplies the
    module identities for programmatic inputs and the foreign ABI itself. -/
theorem renderExport_foreign_origin {p specialized : Checked} {proc symbol : String} {placement : C.Placement} {unit : C.Export}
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
