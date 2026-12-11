import Vive.Core.Foreign.Origins
import Vive.Core.Native.Callable
import Vive.Core.Native.Provenance
import Vive.C.TranslationUnit
import Vive.Core.KeyLower
import Vive.Core.Native.Lowering

/-! Prepare checked roots, validate export symbols and assemble C units. -/
namespace Vive.Core
namespace Native

/-- Shared checked worker emission for the separately admitted owning profile.
    The wrapper supplies its distinct entry-status protocol. -/
def Lowering.owningUnit (l : Lowering) (symbol wrapper : String) : Result String := do
  let p := l.graph
  Capabilities.checkCallable p
  unless l.faulty.isEmpty do throw "owning worker rejects reachable Fault"
  if p.procs.any Parallel.hasGate then throw "owning export requires host cancellation custody for parallel workers"
  if !l.layout.allocators.isEmpty || p.procs.any (·.decl.nativeLeaf.isSome) then throw "owning worker rejects foreign leaves"
  if l.entryFP then throw "owning worker rejects reachable floating arithmetic requiring environment admission"
  discard <| checkForeignSymbols l symbol
  let header := (if l.frames.runtime then ["#include \"vive_frame.h\""] else []) ++ ["#include \"own_layout.h\""]
  return String.intercalate "\n\n" (header ++ l.wordHelpers ++ (← l.definitions) ++ [wrapper])

end Native

/-- Render an already selected concrete closure. Each export checks its
    grants and prepares workers under the requested policy and passes. -/
def renderSpecialized (p : Checked) (proc symbol : String) (trustedModules : List String)
    (placement : C.Placement) (tables : PreparedTables := .empty)
    (prepared : LinearByteFold.PreparedKernels := fun _ => none) (byValue := false)
    (policy : Loops.PolicyFile := {}) (options : Optimizer.Options := {}) (workspace := false) (binding : Option Native.BorrowedABI.Request := none)
    (cBinding : Option HostView.C.Binding := none)
    (describe : Native.Lowering → List C.Worker := fun _ => []) : Result C.Export := do
  checkForeignOrigins p trustedModules
  checkNativeOrigins p trustedModules
  let (embedded, inlineRequested) := match placement with
    | .external => (false, false)
    | .embedded requested => (true, requested)
  let entry ← Native.prepareCallable p proc symbol embedded byValue policy options workspace binding cBinding
  -- Scalar results are committed by the public wrapper. Keep that ABI
  -- adapter and its worker together so the temporaries can become SSA.
  let inlineRoot : Option Native.InlineRoot :=
    if entry.fuseResultAdapter || inlineRequested then some ⟨proc, .always⟩
    else if !embedded && binding.isNone then some ⟨proc, .host⟩ else none
  let workers ← entry.lowering.render inlineRoot tables prepared [entry.wrapper.code] entry.wrapper.snapshots
  let foreigns := if embedded then [] else entry.providers.map fun (name, shape) => Native.foreignPrototype name shape
  let unit := {workers with declarations := entry.includes ++ workers.declarations ++ foreigns}
  let providerObjects ← Native.Object.providerObjects entry.lowering.graph entry.lowering.layout entry.providers
  return { providerObjects, toInterface := entry.wrapper.toInterface, symbol, unit, workers := describe entry.lowering,
           requiresUnsafe := !entry.lowering.layout.allocators.isEmpty || p.procs.any (·.decl.nativeLeaf.isSome),
           providers := entry.providers, runtime := entry.runtime, fpEnvironment := entry.lowering.entryFP,
           usesIeeeRuntime := entry.lowering.usesIeeeRuntime }

/-- Render one checked root with its own foreign grants. Embedded roots give their
    wrapper internal linkage and qualify all file-scope private identifiers. -/
def renderExport (p : Checked) (proc symbol : String) (trustedModules : List String)
    (placement : C.Placement) (policy : Loops.PolicyFile := {}) (options : Optimizer.Options := {}) : Result C.Export := do
  renderSpecialized (← lowerKeys p proc) proc symbol trustedModules placement (policy := policy) (options := options)

/-- Check a source once and retain that origin for its subsequent exports. -/
def prepareExports (p : Checked) (trusted : List String) (shareTables := false) (valueRoots : List String := [])
    (policy : Loops.PolicyFile := {}) (options : Optimizer.Options := {}) (workspaceRoots : List String := []) (binding : Option Native.BorrowedABI.Request := none)
    (cBinding : Option HostView.C.Binding := none) (withInterface := false) : Result (String → String → C.Placement → Result C.Export) := do
  let tables := PreparedTables.forExports p shareTables
  let prepared := tables.mapSuccess LinearByteFold.Analysis.ofWords
  let program : RootReader := if shareTables then p.rootReader else ⟨p.reachableNamed⟩
  let originals := if withInterface then p.proceduresByName else {}
  return fun proc symbol placement => do
    let (graph,named) ← program.select proc
    let describe := if withInterface then Native.workerProvenance originals named graph else fun _ => []
    renderSpecialized graph proc symbol trusted placement tables prepared.find? (valueRoots.contains symbol) policy options (workspaceRoots.contains symbol) binding cBinding describe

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

end Vive.Core
