import Vive.Core.Native.Provenance
import Vive.C.TranslationUnit
import Vive.Core.KeyLower
import Vive.Core.CLayout
import Vive.Core.Native.BorrowedABI
import Vive.Core.Optimize.Inputs
import Vive.Core.Native.Lowering
import Vive.Std.Native

/-! Prepare checked roots, validate export symbols and assemble C units. -/
namespace Vive.Core
namespace Native

private def usesGeneratedSymbol (frames : Frames) (w : Optimizer.Workers.Frame) (base symbol : String) : Bool := Id.run do
  if symbol == base || (w.proc.decl.callback.isSome && symbol == base ++ "_callback") then return true
  if symbol == base ++ "_fp_expr" then
    return match w.proc.decl.nativeLeaf with
      | some (.ambient (.expressionCall ..)) | some (.ambient (.expressionGroup ..)) => true
      | _ => false
  if (Parallel.gates w.proc).any (fun pc =>
    let name := base ++ "_joined_" ++ toString pc
    symbol == name || symbol == name ++ "_frame") then return true
  if symbol == base ++ "_body" then return frames.privateBanks.contains w.proc.decl.name
  if symbol == base ++ "_finite" then return w.finiteRow.isSome
  if symbol == base ++ "_full" then return w.stores.isSome
  if symbol == base ++ "_checked" then return w.checkedInputs.isSome
  return symbol == base ++ "_range" && !w.ranges.guarded.isEmpty

/-- Ambient workers use IEEE runtime names independently of ordinary entry admission. -/
private def Lowering.usesIeeeRuntime (l : Lowering) : Bool :=
  l.fpEnvironment || l.graph.procs.any (fun q => q.decl.nativeLeaf matches some (.ambient _))

/-- Check names after reachable specialization has fixed the generated symbols.
    Reused foreign symbols may vary their ordinary occupancy summary, but their
    C argument shapes must agree. -/
def checkForeignSymbols (l : Lowering) (exported : String) : Result (List (String × Provider)) := do
  let p := l.graph
  let namePrefix := l.layout.namePrefix
  let generated := Thunk.mk fun _ => l.workerFrames.zip (p.procs.map (l.symbol ·.decl.name))
  let calls ← p.procs.filterMapM fun proc => do
    if proc.decl.nativeLeaf matches some (.indirect _) then return none
    let some symbol := proc.decl.foreignSymbol | return none
    let param := fun s => Foreign.checkedParam proc.decl s p.records
    let shape ← match proc.decl.callback with
      | none => proc.decl.args.mapM param
      | some (name,_) => do
        let cb ← p.procedure name
        let fields := cb.decl.args.tail!.map fun s => (s.ty,s.live)
        pure (Foreign.Param.callback fields :: (← proc.decl.args.tail!.mapM param))
    return some (symbol, Provider.call shape)
  let mut shapes : List (String × Provider) := []
  let usesIeeeRuntime := Thunk.mk fun _ => l.usesIeeeRuntime
  for (symbol,shape) in calls ++ l.layout.storageProviders do
    if symbol.startsWith "pthread_" && p.procs.any (fun q => Parallel.hasGate q || q.decl.threadSafeForeign) then
      throw s!"foreign C symbol '{symbol}' conflicts with the concurrent POSIX runtime"
    if symbol == exported then
      throw s!"foreign C symbol '{symbol}' conflicts with the public export symbol"
    if fpRuntimeSymbol symbol && usesIeeeRuntime.get then
      throw s!"foreign C symbol '{symbol}' conflicts with the scalar runtime"
    if ["vv_clz64","vv_ctz64","vv_slots_find","vv_slots_mask","vv_pack_flags"].contains symbol ||
        l.widths.any (fun width => C.signedShiftName namePrefix width == symbol) ||
        l.lanes.any (fun (op,width) => C.laneName namePrefix op width == symbol) ||
        (symbol.startsWith namePrefix && generated.get.any fun (w, base) => usesGeneratedSymbol l.frames w base symbol) then
      throw s!"foreign C symbol '{symbol}' conflicts with a generated procedure symbol"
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
  if !l.layout.allocators.isEmpty || p.procs.any (·.decl.nativeLeaf.isSome) then throw "owning worker rejects foreign leaves"
  if l.fpEnvironment then throw "owning worker rejects reachable floating arithmetic requiring environment admission"
  discard <| checkForeignSymbols l symbol
  let header := (if l.frames.runtime then ["#include \"vive_frame.h\""] else []) ++ ["#include \"own_layout.h\""]
  return String.intercalate "\n\n" (header ++ l.wordHelpers ++ (← l.definitions) ++ [wrapper])

end Native

/-- A length-delimited symbol makes private names distinct even for roots with a common prefix. -/
def embeddedPrefix (symbol : String) : String := s!"vv_local_{symbol.length}_{symbol}_"

/-- Worker plans and the admitted host ABI of a callable C export. -/
structure Native.Callable where
  lowering : Native.Lowering
  wrapper : Native.HostABI.Wrapper
  providers : List (String × Native.Provider)
  includes : List String
  runtime : Bool
  fuseResultAdapter : Bool

/-- Prepare workers for the specialized program after checking its foreign grants. -/
def Native.prepareCallable (p : Checked) (proc symbol : String) (embedded byValue : Bool)
    (policy : Loops.PolicyFile := {}) (options : Optimizer.Options := {}) (workspace := false) (binding : Option Native.BorrowedABI.Request := none)
    (cBinding : Option HostView.C.Binding := none) : Result Native.Callable := do
  let decl ← Native.lookupProc p proc
  let namePrefix := if embedded then embeddedPrefix symbol else "vv_"
  let viewABI ← match binding, cBinding with
    | some _, some _ => throw "C host projections and Rust host bindings require separate exports"
    | some _, none => pure HostView.ABI.callbacks
    | none, c => pure (.direct c)
  let copied := binding.isNone && decl.decl.args.head?.any (fun s => s.live && s.ty == .owner)
  let l ← Native.Lowering.prepare p proc namePrefix copied (admittedByteLoans := true) (policy := policy) (options := options) (viewABI := viewABI)
  if copied then
    let libs := Vive.Std.Native.link ⟨0, {}, false, false⟩ l.protocolOps
    unless libs.linked.isEmpty do throw s!"word-buffer export cannot call library operations ({String.intercalate ", " (libs.linked.map (·.name))})"
  Capabilities.checkCallable l.graph
  let providers ← Native.checkForeignSymbols l symbol
  let concurrent := p.procs.any fun q => Parallel.hasGate q || q.decl.threadSafeForeign ||
    (match q.decl.nativeLeaf with | some (.linked w) => w.parallel | _ => false)
  let wrapper ← match binding with
    | some b => Native.BorrowedABI.render l.toModule decl symbol b
    | none => Native.HostABI.exportWrapper l.toModule decl symbol concurrent embedded byValue workspace
  let header := if embedded then [] else [Native.exportHeader l.fpEnvironment]
  let runtime := copied || l.frames.runtime
  let header := (if runtime then ["#include \"vive_frame.h\""] else []) ++ header
  let header := if concurrent then header ++ ["#include <pthread.h>"] else header
  let results := decl.decl.args.countP fun s => !s.live && s.ty.isScalar &&
    (decl.decl.liveOnExit true s || decl.decl.liveOnExit false s)
  let fuse := results > 1 && !l.frames.banked proc
  return ⟨l,wrapper,providers,header,runtime,fuse⟩

private def renderSpecialized (p : Checked) (proc symbol : String) (trustedModules : List String)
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
    if entry.fuseResultAdapter || inlineRequested then some ⟨proc, false⟩
    else if !embedded && binding.isNone then some ⟨proc, true⟩ else none
  let workers ← entry.lowering.render inlineRoot tables prepared [entry.wrapper.code]
  let foreigns := if embedded then [] else entry.providers.map fun (name, shape) => Native.foreignPrototype name shape
  let unit := {workers with declarations := entry.includes ++ workers.declarations ++ foreigns}
  let providerObjects ← Native.Object.providerObjects entry.lowering.graph entry.lowering.layout entry.providers
  return { providerObjects, toInterface := entry.wrapper.toInterface, symbol, unit, workers := describe entry.lowering,
           requiresUnsafe := !entry.lowering.layout.allocators.isEmpty || p.procs.any (·.decl.nativeLeaf.isSome),
           providers := entry.providers, runtime := entry.runtime, fpEnvironment := entry.lowering.fpEnvironment,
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
