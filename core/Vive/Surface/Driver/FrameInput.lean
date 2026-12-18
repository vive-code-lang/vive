-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Entries
import Vive.Core.Declarations.Requirements
import Vive.Compiler.Load
import Vive.Source.Signature.Render
import Vive.Surface.Driver.Origins
import Vive.Surface.Driver.Module

namespace Vive.Surface.Driver
open Lean _root_.System

namespace FrameRequest

/-- Names visible from the exported root, before specialization. -/
structure Physical where
  root : Source.Module
  locals : Std.HashMap String Core.Proc
  imported : Std.HashSet String
  /-- Plain procedure text cannot carry the root's lexical authority or binding metadata. -/
  retainSource : Bool
  factories : Source.Symbols

def Physical.occupied (m : Physical) (name : String) : Bool :=
  m.locals.contains name || m.imported.contains name

structure Input where
  name : String
  root : Source.Module
  dependencies : List Source.Module
  files : Source.Files
  providers : List String
  declarations : Frontend.SourceDeclarations
  checked : Core.Checked
  workerNames : Source.Symbols
  entries : Thunk Source.Module
  physical : Thunk Physical
  requirements : Thunk (Source.Symbols × Core.Declarations.RequirementView)
  selection : Core.Admission.Selection

/-- Capture physical file imports through the same loader as Core and package clients. -/
def capture (req : FileRequest) (retainReaderTypes := false) :
    IO (Source.Files × List String) := do
  let entry := req.entry
  let buffers := req.files
  let supplied := (entry.toString,req.text) :: buffers.toList
  let providers ← ModuleGraph.providerPaths (← IO.ofExcept (providerFiles req.options)) buffers
  let files ← Source.loadEntry entry supplied providers retainReaderTypes
  -- Release definition-time roles before lowering a file with no public templates.
  let files := if retainReaderTypes && (files.exports.getD files.texts.head!.1 {}).templates.isEmpty then
      {files with readerInputs? := none}
    else files
  let selected := ((files.dependencies.getD entry.toString []).take providers.length).reverse
  return (files,selected)

/-- A reexported method can share its name with a table. Report the
    method as a function and keep the table in the data section. -/
private def frameNames (files : Source.Files) (file : String) :=
  let names := files.exports.getD file {}
  Source.FileExports.overlay names.tables names.procedures

/-- The caller's lexical name and the checked worker can differ. -/
def Input.symbol (i : Input) (name : String) :=
  let root := frameNames i.files i.root.file.get!
  let key := Source.Targets.name name
  match root[key]? with
  | some target => if name == key then target else target ++ name.drop key.length
  | none => name

/-- Extend the selection view without copying imported workers into the
    module that will be admitted. Keep authored roles on every alias. -/
private def publicView (files : Source.Files) (root : Source.Module) (deps : List Source.Module) :
    Source.Module := Id.run do
  if deps.isEmpty then return root
  let aliases := (frameNames files root.file.get!).filter (· != ·)
  if aliases.isEmpty then return root
  let names := Source.Symbols.labels aliases
  let mut declarations := root.declarations
  for m in deps do
    for d in m.declarations do
      let some p := d.procedure | continue
      let key := Source.Targets.name p.name
      for n in names.spellings key do
        declarations := declarations.push (d.renameProcedure (n ++ p.name.drop key.length))
  return {root with declarations}

/-- A column worker, a shadowed table or an unselected row index can
    serve a read without having a printable call name. -/
private def hiddenTables (files : Source.Files) (file : String) (modules : List Source.Module) :
    Std.HashSet String := Id.run do
  let names := files.names.getD file {}
  let workers := (files.frameImports.getD file {}).calls.tables.workers
  let mut hidden := {}
  for m in modules do
    for d in m.declarations do
      if !d.isColumn then continue
      let key := d.words[1]!
      if m.file != some file || names.symbol key != key then hidden := hidden.insert key
  for (label,id) in names.tables do
    if names.procedures.contains label then hidden := hidden.insert id
    if let some (.rows key) := workers[id]? then hidden := hidden.insert key
  if hidden.isEmpty then return hidden
  for (label,id) in names.tables do hidden := hidden.erase (names.procedures.getD label id)
  return hidden

/-- Imported expansions keep their lexical scope. Inferred places
    can also carry a private nominal the caller has no name for. -/
private def needsScope (files : Source.Files) (root : Source.Module) (modules : List Source.Module)
    (factories : Source.Symbols) :=
  let file := root.file.get!
  let captured := (files.preparedFrames[file]?.bind (·.expansion)).any fun e =>
    e.sites.any fun row => row.file.isSome && row.file != e.localFamilyFile
  let names : Thunk Frame.TypeNames := Thunk.mk fun _ =>
    Source.preferredNames (files.names.getD file {}).nominals
  let hidden := fun (ty : String) => ty.contains '#' && (names.get.resolve ty).contains '#'
  let imported := !modules.tail.isEmpty
  let hiddenSlot := fun (s : String) => s.contains '#' && (Source.annotation? s).any (hidden ·.2)
  let tables := hiddenTables files file modules
  -- An alias can conceal the product that grants `..0` or one of its type arguments.
  let inaccessible := fun (l : Source.Line) =>
    (Source.Targets.selected l.words id).any fun app =>
      let name := Source.Targets.name app
      tables.contains name || factories[name]?.any fun ty =>
        hidden (Source.Targets.withName app name ty)
  captured || root.declarations.any fun d =>
    !d.callSites.isEmpty ||
    ((!tables.isEmpty || !factories.isEmpty) && d.body.any inaccessible) ||
    d.procedure.any (fun p =>
      -- Raw headers cannot publish protected labels or rename fields owned by a frame.
      (p.frame.logical.isNone && (!(Frontend.Layouts.protectedRoles d.sourceSlots).isEmpty ||
        (imported && (p.frame.ok.fields.any hiddenSlot || p.frame.err.fields.any hiddenSlot)))) ||
      p.frame.entry.any fun
      | .slot f => f.type.any hidden
      | .group w => w.contains '#' && (Source.frameMarker names.get.bindings w).contains '#'
      | _ => false) ||
    d.body[0]?.any fun l => match l.content with
      | .text ("locals" :: slots) => slots.any hiddenSlot
      | _ => false

/-- Export input access modes and the loans inferred from logical
    roles before specializing any generic declarations. -/
private def physicalModule (files : Source.Files) (root : Source.Module) (modules : List Source.Module)
    (program : Core.Program) (bound : Bool) : Physical := Id.run do
  let origin := root.file.getD ""
  let mut locals : Std.HashMap String Core.Proc := {}
  let mut imported : Std.HashSet String := {}
  let grants := (files.frameImports.getD origin {}).calls.emptyOwners.insertMany
    (files.preparedFrames.getD origin {}).scope.calls.emptyOwners
  let factories := grants.fold (fun m ty worker => m.insert worker ty) ({} : Source.Symbols)
  -- A dependency can import an issuer type back and specialize on it.
  let ownsTypes := !(files.names.getD origin {}).own.nominals.isEmpty
  let returnsToRoot := fun (m : Source.Module) => (files.dependencies.getD (m.file.getD "") []).contains origin
  let mut retainSource := bound || (ownsTypes && modules.any returnsToRoot) ||
    program.records.any (·.peer == some origin) || needsScope files root modules factories
  let mut members := false
  let mut generic := false
  for p in program.procs do
    if p.origin == origin then
      locals := locals.insert p.name p
      generic := generic || (!p.isPrivate && !p.params.isEmpty)
      -- A caller binds its own receiver to the original method or policy.
      if !p.isPrivate && (p.isMethod || p.policyDefault) then retainSource := true
      else if p.interfaceMember.isSome then
        members := true
        -- A plain method cannot infer a parameter absent from every slot.
        retainSource := retainSource ||
          p.params.any (fun name => !p.args.any (fun s => s.ty.anyTerm (· == .var name)))
      if p.isPrivate && p.args.any (fun a => Identifier.privateName a.name &&
          !(p.sourceSlots.lookup a.name).any (·.contains '.')) then retainSource := true
    else if !p.isPrivate then
      imported := imported.insert p.name
      -- A caller may bind even a type that appears only in a helper body.
      if ownsTypes && (p.isMethod || p.policyDefault) then retainSource := true
    else if p.peer? == some origin then retainSource := true
  -- An original receiver cannot select an override for a copied nominal.
  -- Plain methods also lose generic implementations and dynamic dispatch.
  let nominal := fun (t : Core.Ty) => t.anyTerm fun | .named .. => true | _ => false
  if members || generic then
    retainSource := retainSource || program.bindings.any (fun b => b.origin == origin &&
      (!b.params.isEmpty || (generic && b.types.any nominal))) ||
      (members && program.records.any (fun r => r.origin == origin && !r.vtable.isEmpty))
  let declarations := root.declarations.map fun d => Id.run do
    let some p := d.procedure | return d
    if p.frame.logical.isNone then return d
    let some q := locals[Source.Targets.name p.name]? | return d
    return (exactLoanFrame? p.frame q.args).elim d d.withFrame
  return ⟨{root with declarations},locals,imported,retainSource,factories⟩

/-- File capture has already succeeded. Preserve token diagnostics from
    lowering and classify pure Core refusals before crossing into IO. -/
private def admitted (files : Source.Files) (result : Except String α) : IO α :=
  IO.ofExcept <| result.mapError fun why =>
    let message := Compiler.Diagnostic.file files why
    if (diagnostic? why).isSome then message
    else (CoreRejection.admission files.sourcePaths.toList message).compress

def moduleName (files : Source.Files) (path : FilePath) : String :=
  (files.preambles[files.texts.head!.1]?.bind (·.owner?)).getD (path.fileStem.getD path.toString)

def load (req : FileRequest) (retainReaderTypes := false) : IO Input := do
  let (files,providers) ← capture req retainReaderTypes
  let modules ← admitted files files.modules
  let declarations ← admitted files (Frontend.declarations modules)
  let program := declarations.program
  let some root := modules.head? | throw (IO.userError "missing frame module")
  let (checked,workers,selected,requirements) ← admitted files <| Core.withRequirements program fun scope methods checked workers rows selected =>
    (checked,workers,selected,Thunk.mk fun _ =>
      let symbols := frameNames files root.file.get!
      -- A file of physical headers alone can omit the lexical procedure index.
      let names := if !symbols.isEmpty then Source.preferredNames symbols else
        Std.HashMap.ofList <| root.declarations.toList.filterMap fun d => do
          guard (!d.isPrivate && d.emptyValue?.isNone)
          let key := Source.Targets.name (← d.procedure).name
          return (key,key)
      let procs := Std.HashMap.ofList (scope.procs.map fun p => (p.name,p))
      let publicTypes? : Option Source.Reachable.Paths := if methods.isEmpty then none else
        some (files.exports.values.foldl (fun ids f => ids.insertMany f.nominals.values) {})
      let caller := Core.Declarations.LocalNames.mk none names publicTypes?
      let view : Core.Declarations.RequirementView := ⟨Analysis.Associations.table methods,rows,procs,program.records,some caller,{}⟩
      (symbols,if workers.isEmpty then view else view.childFrames checked.procs workers))
  return ⟨moduleName files req.path,root,modules.tail,files,providers,declarations,checked,workers,
    Thunk.mk (fun _ => publicView files root modules.tail),
    Thunk.mk (fun _ =>
      -- A lowered header omits import proc. Keep the declarations that
      -- supplied its worker, including bindings in a dependent file.
      let bound := !providers.isEmpty || files.preparedFrames.values.any fun frame => !frame.scope.calls.bindings.isEmpty
      physicalModule files root modules program bound),requirements,selected⟩

end FrameRequest
end Vive.Surface.Driver
