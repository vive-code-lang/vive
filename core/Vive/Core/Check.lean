import Vive.Core.Check.Bodies
import Vive.Core.Check.Declarations
import Vive.Core.Check.Capabilities
import Vive.Core.Check.Spawn
import Vive.Core.CallEnvironment
import Vive.Core.Check.Inputs
import Vive.Core.ExclusiveSlices
import Vive.Core.ScalarInputs
import Vive.Core.Requirements
import Vive.Core.TableCheck
import Vive.Core.Instantiation
import Vive.Core.AdmissionInstances

/-! Check element procedures once, with the element type abstract. Each edge of a
    fallible move carries its own ownership state; a caller applies exactly the
    signature checked at the callee's returns. -/
namespace Vive.Core

open Check

private def sourceRequirements (a : ExclusiveSlices.Authored) (scope : ProcedureScope)
    (rows : Requirements.Table) : Std.HashMap String String × Requirements.Table :=
  let names := a.scope.procs.filterMap fun d => (a.target? scope d.name).map (d.name, ·)
  let sourceNames := Std.HashMap.ofList (names.map Prod.swap)
  let sourceName := fun n => sourceNames[n]?.getD n
  let duties := names.foldl (init := {}) fun out (source, checked) => match rows[checked]? with
    | some row => out.insert source (row.map (·.rename sourceName))
    | none => out
  (sourceNames,duties)

structure Admission.Prepared where
  sourceScope : ProcedureScope
  sourceMethods : MethodTable
  checked : Checked
  sources : List Proc
  /-- Recover authored names and duties after exclusive children acquire workers. -/
  project : Requirements.Table → Std.HashMap String String × Requirements.Table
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

/-- Reconstructed calls already refer to ordinary workers. Expanding a
    virtual parameter here would renumber their retained projection homes. -/
def Admission.lowerSlices (rechecking : Bool) (p : Program) (headers : List Proc) (imports : Imports) (memo : Option Memo) :=
  if rechecking then pure (p,[],none,[])
  else ExclusiveSlices.lower p headers imports.slices ((memo.map (·.package)).getD "")
    (templates := (memo.map (·.templateFiles)).getD {})

/-- Bind the names in a procedure header without changing its body or formals. -/
def Admission.bindBody (scope : ProcedureScope) (d : Proc) : Result Proc := do
  if let some (name,types) := d.callback then
    let target ← atSource d.location (scope.resolveBinding d.origin name d.callbackIssuer? "callback")
    let types ← if !types.isEmpty || target.params.isEmpty then pure types else do
      let some actual := d.args.head? | throw "missing callback context"
      let some formal := target.args.head? | throw "missing callback receiver"
      let bindings ← inferCallBinding name [] formal.ty actual.ty
      inferredCallTypes name target.params bindings
    return {d with callback := some (target.name,types)}
  else if let some spec := d.byteMap then
    let mapper ← atSource d.location (scope.resolveBinding d.origin spec.mapper spec.issuer? "map procedure")
    return { d with byteMap := some { spec with mapper := mapper.name } }
  else
    return d

/-- An imported child already has a method-table key. Check new bindings
    against its authored frame without registering a second method. -/
def Admission.methodScope (scope : ProcedureScope) (slices : List SliceInterface) : ProcedureScope :=
  if slices.isEmpty then scope else Id.run do
    let mut aliases : Std.HashSet String := {}
    let mut publics := scope.publics
    let mut locals := scope.locals
    for s in slices do
      let some name := s.entries.lookup "" | continue
      let d := {s.source with name}
      aliases := aliases.insert s.source.name
      if d.isPrivate then locals := locals.insert (d.origin,s.source.name.takeWhile (· != '@')) d
      else publics := publics.insert s.source.name d
    let procs := scope.procs.filter fun d => !aliases.contains d.name
    return {scope with procs,publics,locals,linked := procIndex _}

def Admission.bindBodies (p : Program) (rechecking : Bool)
    (imports : Admission.Imports) (memo : Option Admission.Memo) : Result Admission.BoundBodies := do
  let sources ← p.procs.mapM (Admission.expandInput rechecking)
  let headers := imports.members.map (·.signature)
  let p ← Check.parallelProviders {p with procs := sources} headers
  let (p, workers, authored, residents) ← Admission.lowerSlices rechecking p headers imports memo
  let localScope ← ProcedureScope.bind p.procs (p.privateLinks memo.isSome)
  let scope ← localScope.addImports headers
  let bodyCalls := ExclusiveSlices.callScope scope headers workers authored
  -- Private names are assigned after all generated workers enter the program.
  let residentEdits ← residents.mapM fun (worker, edit) => do
    let target ← bodyCalls.resolveBinding worker.origin edit.target (worker.body.findSome? (·.issuedIn))
    pure ((scope.locals.getD (worker.origin,worker.name) worker).name, {edit with target := target.name})
  let localBodies ← localScope.procs.mapM (bindBody scope)
  let p : Program := { p with procs := localBodies ++ headers }
  let records ← Check.checkDeclarations p (some localBodies) rechecking
  let sourceScope := (authored.map (·.scope)).getD scope
  let sourceMethods ← Methods.link p (Admission.methodScope sourceScope imports.slices) imports.methods
  let methods ← match authored with
    | none => pure sourceMethods
    | some source => source.linkMethods scope sourceMethods
  return {
    source := p, locals := localBodies, calls := bodyCalls, methods, records, residentEdits,
    sourceScope, sourceMethods, scope, authored}

def Admission.BoundBodies.batch (b : BoundBodies) (imports : Admission.Imports) :=
  prepareBodies b.source b.locals b.calls b.methods imports

def Admission.BoundBodies.check (b : BoundBodies) (imports : Admission.Imports) (memo : Option Admission.Memo) : Result Admission.Prepared := do
  let (procs,rows) ← (b.batch imports).check b.locals memo
  let checked := Methods.inheritPromises <| ByteLiterals.intern {
    records := b.records, procs := procs ++ imports.members.map (·.checked),
    methods := b.methods, residentEdits := b.residentEdits ++ imports.residents}
  let scope := b.scope
  let authored := b.authored
  let slices := (memo.bind fun m => authored.map (·.interfaces scope m.templateFiles)).getD []
  return ⟨b.sourceScope,b.sourceMethods,checked,b.source.procs,
    (fun requirements => authored.elim ({},requirements) fun a => sourceRequirements a scope requirements),
    rows,slices⟩

def Admission.prepareBindings (p : Program) (rechecking : Bool)
    (imports : Admission.Imports) (memo : Option Admission.Memo) : Result Admission.Prepared := do
  (← Admission.bindBodies p rechecking imports memo).check imports memo

/-- Admission visits concrete instances even when their safety checks can
    share the abstract bodies. Keep their identities for declaration queries. -/
structure Admission.Selection where
  initial : List ProcInstance
  graph? : Option Checked

def Admission.checkBindings (p : Program) (rechecking : Bool)
    (finish : Admission.Prepared → Admission.Selection → Requirements.Table → α)
    (imports : Admission.Imports := {}) (memo : Option Admission.Memo := none) : Result α := do
  let unit ← Admission.prepareBindings p rechecking imports memo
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
  Spawn.check checked
  Capabilities.check checked
  return finish unit ⟨initial,if specialized then some safety else none⟩ requirements

/-- Local bodies retain their source names. The selected graph, when
    needed for safety, includes concrete instances across dependencies. -/
structure Admission.Snapshot where
  checked : Checked
  selection : Admission.Selection
  requirements : Requirements.Table
  rows : List Admission.Row
  slices : List SliceInterface

abbrev Admission.Snapshot.initial (s : Snapshot) := s.selection.initial
abbrev Admission.Snapshot.selected (s : Snapshot) := s.selection.graph?

/-- Package admission checks local bodies against independently admitted dependencies.
    Global method selection and requirement discharge still see the linked declarations. -/
def checkPackage (p : Program) (imports : Admission.Imports) (memo : Admission.Memo) : Result Admission.Snapshot :=
  Admission.checkBindings p false (fun unit selected table =>
    ⟨unit.checked, selected, table, unit.rows, unit.slices⟩) imports (some memo)

/-- A source program earns all child bounds during exclusive-slice lowering. -/
def withCheckedBindings (p : Program) (finish : ProcedureScope → MethodTable → Checked → α) : Result α :=
  Admission.checkBindings p false fun unit _ _ => finish unit.sourceScope unit.sourceMethods unit.checked

/-- Declaration tools receive the requirements inferred during the same admission. -/
def withRequirements (p : Program)
    (finish : ProcedureScope → MethodTable → Checked → Std.HashMap String String → Requirements.Table → α) :
    Result α := Admission.checkBindings p false fun unit _ table =>
      let (workers,rows) := unit.project table
      finish unit.sourceScope unit.sourceMethods unit.checked workers rows

/-- Use the source name bindings and checked program from the same check. -/
def withChecked (p : Program) (finish : ProcedureScope → Checked → α) : Result α :=
  withCheckedBindings p fun scope _ checked => finish scope checked

/-- Check source programs before native specialization. Primitive move/failure
    semantics and explicitly declared foreign ABI/exit/no-unwind summaries
    are trusted; foreign declarations do not have a checked implementation. -/
def check (p : Program) : Result Checked := withChecked p fun _ checked => checked

end Vive.Core
