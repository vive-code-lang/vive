import Vive.Core.Check.Bodies
import Vive.Core.Check.Capabilities
import Vive.Core.CallEnvironment
import Vive.Core.ByteMap
import Vive.Core.ExclusiveSlices
import Vive.Core.ScalarInputs
import Vive.Core.Requirements
import Vive.Core.TableCheck
import Vive.Core.KeyLower.Concrete
import Vive.Core.AdmissionInstances

/-! Check element procedures once, with the element type abstract. Each edge of a
    fallible move carries its own ownership state; a caller applies exactly the
    signature checked at the callee's returns. -/
namespace Vive.Core

open Check

private def sourceRequirements (a : ExclusiveSlices.Authored) (scope : ProcedureScope)
    (rows : Requirements.Table) : Requirements.Table :=
  let names := a.scope.procs.filterMap fun d => (a.target? scope d.name).map (d.name, ·)
  let sourceNames := Std.HashMap.ofList (names.map Prod.swap)
  let sourceName := fun n => sourceNames[n]?.getD n
  names.foldl (init := {}) fun out (source, checked) => match rows[checked]? with
    | some row => out.insert source (row.map (·.rename sourceName))
    | none => out

structure Admission.Prepared where
  sourceScope : ProcedureScope
  sourceMethods : MethodTable
  checked : Checked
  sources : List Proc
  project : Requirements.Table → Requirements.Table
  rows : List Admission.Row
  slices : List SliceInterface

/-- The linked declarations and scope at the start of body checking.
    The original scope is retained for projecting the public interface. -/
structure Admission.BoundBodies where
  source : Program
  locals : List Proc
  calls : ProcedureScope
  methods : MethodTable
  records : List Record
  residentEdits : List (String × ResidentCall)
  sourceScope : ProcedureScope
  sourceMethods : MethodTable
  scope : ProcedureScope
  authored : Option ExclusiveSlices.Authored

def Admission.expandInput (rechecking : Bool) (source : Proc) : Result Proc :=
  -- Child windows come only from checked split lowering, including for
  -- programmatic input. A map's definition is its canonical loop.
  let d := if rechecking then source else {source with
    childWindows := [], stagedResults := []
    args := source.args.map fun s => {s with placeHome := none}
    locals := source.locals.map fun s => {s with placeHome := none} }
  match d.byteMap with
  | some spec =>
    if d.floatFamily then pure d
    else pure { (spec.elaborate d.name d.origin d.location d.isPrivate) with sourceName := d.sourceName }
  -- A concrete image reifies the entry copies as ordinary instructions.
  -- Its public names still identify the bindings used in the body.
  | none => atSource d.location (if rechecking then ValueInputs.recheck d else ValueInputs.expand d)

def Admission.callScope (scope : ProcedureScope) (imports : Admission.Imports)
    (workers : List Proc) (authored : Option ExclusiveSlices.Authored) : ProcedureScope :=
  -- Generated names are fresh across every input declaration and call token.
  -- Expose only these private workers while resolving the synthesized bodies.
  let published := workers.foldl (fun names (d : Proc) => names.insert d.name (scope.locals.getD (d.origin,d.name) d)) scope.publics
  let published := ((authored.map (·.importedNames)).getD []).foldl (init := published) fun names (alias,target) =>
    (imports.members.find? (·.signature.name == target)).elim names fun m => names.insert alias m.signature
  {scope with publics := published}

/-- Reconstructed calls already refer to ordinary workers. Expanding a
    virtual parameter here would renumber their retained projection homes. -/
def Admission.lowerSlices (rechecking : Bool) (p : Program) (headers : List Proc) (imports : Imports) (memo : Option Memo) :=
  if rechecking then pure (p,[],none,[])
  else ExclusiveSlices.lower p headers imports.slices ((memo.map (·.package)).getD "")

def Admission.bindBodies (p : Program) (rechecking : Bool)
    (imports : Admission.Imports) (memo : Option Admission.Memo) : Result Admission.BoundBodies := do
  let sources ← p.procs.mapM (Admission.expandInput rechecking)
  let headers := imports.members.map (·.signature)
  let p ← Check.parallelProviders {p with procs := sources} headers
  let (p, workers, authored, residents) ← Admission.lowerSlices rechecking p headers imports memo
  let localScope ← ProcedureScope.bind p.procs memo.isSome
  let scope ← localScope.addImports headers
  let bodyCalls := Admission.callScope scope imports workers authored
  -- Private names are assigned after all generated workers enter the program.
  let residentEdits ← residents.mapM fun (worker, edit) => do
    let target ← bodyCalls.resolve worker.origin edit.target
    pure ((scope.locals.getD (worker.origin,worker.name) worker).name, {edit with target := target.name})
  let mut bodies := []
  for d in localScope.procs do
    if d.floatFamily then
      for body in ← Check.floatImplementations scope d do bodies := body :: bodies
    else if let some (name,types) := d.callback then
      let target ← atSource d.location (scope.resolve d.origin name "callback")
      let types ← if !types.isEmpty || target.params.isEmpty then pure types else do
        let some actual := d.args.head? | throw "missing callback context"
        let some formal := target.args.head? | throw "missing callback receiver"
        let bindings ← inferCallBinding name [] formal.ty actual.ty
        inferredCallTypes name target.params bindings
      bodies := {d with callback := some (target.name,types)} :: bodies
    else if let some spec := d.byteMap then
      let mapper ← atSource d.location (scope.resolve d.origin spec.mapper "map procedure")
      bodies := { d with byteMap := some { spec with mapper := mapper.name } } :: bodies
    else
      bodies := d :: bodies
  let localBodies := bodies.reverse
  let p : Program := { p with procs := localBodies ++ headers }
  let records ← Check.checkDeclarations p (some localBodies) rechecking
  let sourceScope := (authored.map (·.scope)).getD scope
  let sourceMethods ← Methods.link p sourceScope imports.methods
  let methods ← match authored with
    | none => pure sourceMethods
    | some source => source.linkMethods scope sourceMethods
  return {
    source := p, locals := localBodies, calls := bodyCalls, methods, records, residentEdits,
    sourceScope, sourceMethods, scope, authored}

def Admission.BoundBodies.batch (b : BoundBodies) (imports : Admission.Imports) :=
  prepareBodies b.source b.locals b.calls b.methods imports

def Admission.BoundBodies.check (b : BoundBodies) (imports : Admission.Imports) (memo : Option Admission.Memo)
    (excludedFaults : Std.HashSet String) : Result Admission.Prepared := do
  let (procs,rows) ← (b.batch imports).check b.locals memo excludedFaults
  let checked := Methods.inheritPromises <| ByteLiterals.intern {
    records := b.records, procs := procs ++ imports.members.map (·.checked),
    methods := b.methods, residentEdits := b.residentEdits ++ imports.residents}
  let scope := b.scope
  let authored := b.authored
  let slices := if memo.isSome then (authored.map (·.interfaces scope)).getD [] else []
  return ⟨b.sourceScope,b.sourceMethods,checked,b.source.procs,
    (fun requirements => authored.elim requirements fun a => sourceRequirements a scope requirements),
    rows,slices⟩

def Admission.prepareBindings (p : Program) (rechecking : Bool)
    (imports : Admission.Imports) (memo : Option Admission.Memo)
    (excludedFaults : Std.HashSet String) : Result Admission.Prepared := do
  (← Admission.bindBodies p rechecking imports memo).check imports memo excludedFaults

/-- Defaults and nominal implementations can introduce obligations at the selected type instance. -/
def MethodTable.preparesInstances (methods : MethodTable) : Bool :=
  methods.any fun (_, b) => b.hasDefault || !b.receivers.isEmpty || !b.families.isEmpty

def Admission.checkBindings (p : Program) (rechecking : Bool)
    (finish : Admission.Prepared → Option Checked → Requirements.Table → α)
    (imports : Admission.Imports := {}) (memo : Option Admission.Memo := none)
    (excludedFaults : Std.HashSet String := {}) : Result α := do
  let unit ← Admission.prepareBindings p rechecking imports memo excludedFaults
  let checked := unit.checked
  let logicalInstances := checked.needsLogicalInstances
  let specialized := checked.methods.preparesInstances || logicalInstances
  finiteNativeInstantiations checked
  unless specialized do
    ScalarInputs.checkUses checked unit.sources
  let initial ← checked.methodInstances (visitOrdinary := logicalInstances)
  CallEnvironment.checkCallbacks checked initial
  let (safety, instances) ← if specialized then do
    Requirements.checkInstances checked initial
    let (safety, visits, sources) ← AdmissionInstances.prepare checked initial unit.sources
    ScalarInputs.checkUses safety sources
    pure (safety, visits)
  else pure (checked, initial)
  CallEnvironment.checkLoans checked safety initial instances
  let requirements ← Requirements.infer safety instances imports.requirements
  checkTables checked
  Capabilities.check checked
  return finish unit (if specialized then some safety else none) requirements

/-- Local bodies retain their source names. The selected graph, when
    needed for safety, includes concrete instances across dependencies. -/
structure Admission.Snapshot where
  checked : Checked
  selected : Option Checked
  requirements : Requirements.Table
  rows : List Admission.Row
  slices : List SliceInterface

/-- Package admission checks local bodies against independently admitted dependencies.
    Global method selection and requirement discharge still see the linked declarations. -/
def checkPackage (p : Program) (imports : Admission.Imports) (memo : Admission.Memo) : Result Admission.Snapshot :=
  Admission.checkBindings p false (fun unit selected table =>
    ⟨unit.checked, selected, unit.project table, unit.rows, unit.slices⟩) imports (some memo)

/-- A source program earns all child bounds during exclusive-slice lowering. -/
def withCheckedBindings (p : Program) (finish : ProcedureScope → MethodTable → Checked → α) : Result α :=
  Admission.checkBindings p false fun unit _ _ => finish unit.sourceScope unit.sourceMethods unit.checked

/-- Declaration tools receive the requirements inferred during the same admission. -/
def withRequirements (p : Program) (finish : ProcedureScope → MethodTable → Checked → Requirements.Table → α) :
    Result α := Admission.checkBindings p false fun unit _ table =>
      finish unit.sourceScope unit.sourceMethods unit.checked (unit.project table)

/-- Concrete instances retain the certified bounds of the checked bodies from
    which their instructions were rebuilt. User input cannot construct an image. -/
def KeyLower.ConcreteImage.recheck (image : KeyLower.ConcreteImage) : Result Checked :=
  Admission.checkBindings image.program true (fun unit _ _ => unit.checked) (excludedFaults := image.excludedFaults)

/-- Use the source name bindings and checked program from the same check. -/
def withChecked (p : Program) (finish : ProcedureScope → Checked → α) : Result α :=
  withCheckedBindings p fun scope _ checked => finish scope checked

/-- Check source programs before native specialization. Primitive move/failure
    semantics and explicitly declared foreign ABI/exit/no-unwind summaries
    are trusted; foreign declarations do not have a checked implementation. -/
def check (p : Program) : Result Checked := withChecked p fun _ checked => checked

end Vive.Core
