-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Bodies
import Vive.Source.Module.Files
import Vive.Source.Module.Frame
import Vive.Source.ValueContracts

/-! Translate standalone text or the prepared declarations of a captured
    file. Collect errors and modules in source order. -/
namespace Vive.Source

private def lowerFrame (p : Surface.Frame.Pending) (path : String) (imports : FrameInterface := {}) :
    Except String (Module × Surface.Frame.Callables) := do
  let unit := p.unit.bindCounts imports.calls.nominals
  let env := imports.includeProvider (← FrameInterface.ofModule unit)
  let calls := env.calls
  let mut declarations := #[]
  let mut helpers : Surface.GeneratedHelpers := {}
  for d in unit.declarations do
    let body? := p.body? d
    let group ← match body? with
      | none =>
        if d.words.head? == some "codes" then do
          let d ← Surface.Frame.CodeColumns.qualify d id
          Surface.Frame.CodeColumns.elaborate env.codes d id
        else if NumericTables.starts d.words then NumericTables.expand d
        else Surface.Frame.elaborateDeclaration env.calls env.shapes d
      | some body =>
        Surface.Frame.lower path p.unit.file d body.tokens body.logical (members := body.members)
          (shapes := env.shapes) (calls := calls) (tables := env.tables)
    let (seen,group) := if body?.isSome then helpers.collect group else (helpers,group)
    helpers := seen
    declarations := declarations ++ group
  return ({p.unit with declarations},calls)

def hasEmbedded (src : String) :=
  Rows.any src Braced.starts

def bodyContext (file : Option String) (imports : FrameInterface) (prepared : FrameSource) (retain : Bool) : Bodies.Context :=
  let interface := imports.includeProvider prepared.localScope
  let tables := prepared.privateTables.fold (fun m n t => m.insert n t) interface.tables
  {file,headers := prepared.headers,interfaces := prepared.interfaces,calls := interface.calls,
   tables,codes := interface.codes,retain,sites := prepared.expansion.map (·.sites) |>.getD #[],
   surfaceNotes := prepared.expansion.isSome || !prepared.headers.isEmpty || !prepared.interfaces.isEmpty}

def FrameInterface.knowsType (s : FrameInterface) (name : String) : Bool :=
  s.calls.knowsType name || (s.shapes.lookup? name).isSome

def FrameSource.checkNames (prepared : FrameSource) (imports : FrameInterface) : Except String Unit :=
  let hasCall := fun name =>
    prepared.scope.calls.contains name || imports.calls.contains name ||
    (prepared.scope.calls.memberTarget? name).isSome || (imports.calls.memberTarget? name).isSome
  let hasCode := fun name => (prepared.scope.codes.group? name).isSome || (imports.codes.group? name).isSome
  prepared.localNames.check imports.knowsType hasCall hasCode

/-- Child projections use the imported layout and the current file's
    names for the nested record. -/
def Bodies.Context.initialShapes (ctx : Bodies.Context) (imports : FrameInterface) (prepared : FrameSource) :=
  imports.shapes.withChildNames (ctx.calls.childNames prepared.scope.calls)

def coreBodies (source : String) (file : Option String) (imports : FrameInterface)
    (prepared : FrameSource) (retain : Bool) : Except String (Module × Embedded) := do
  prepared.checkNames imports
  let ctx := bodyContext file imports prepared retain
  ctx.read source (ctx.initialShapes imports prepared)

/-- Recover Surface blocks while they still carry tokens or authored text. -/
def embeddedBodies (source file : String) (scope : FrameInterface) : Except String (Module × Embedded) := do
  let prepared ← frameHeaders source (some file) false ⟨scope.calls.nominals,scope.inputs?⟩ id scope.codes
  coreBodies source (some file) scope prepared true

def parseCore (source : String) (file : Option String := none) (imports : FrameInterface := {})
    (prepared? : Option FrameSource := none) : Except String Module := do
  let prepared ← match prepared? with
    | some p => pure p
    | none =>
      if needsFrameImports source then
        prepareFrame source file (imports.bodyTemplates source file) false {inputs? := imports.inputs?} imports.codes
      else pure {}
  if let some expanded := prepared.expansion then
    let (m,_) ← (coreBodies expanded.source file imports prepared false).mapError (expanded.locateError file)
    return {m with declarations := m.declarations.map (locateDeclaration expanded)}
  Prod.fst <$> coreBodies source file imports prepared false

def lowerGraph (graph : Surface.ModuleGraph) : Except String Surface.Frontend.LinkedModule := do
  (← Surface.Frontend.admit graph).lowerLinked

/-- The pure reader handles standalone text and replay snapshots. File loading also
    supplies all lexical imports captured by the filesystem reader. -/
def parse (source : String) (file : Option String := none) : Except String Module := do
  if Surface.Frame.isModule source then
    let path := file.getD "<source>"
    let (_,frame,_) ← frameWithValues path source file
    return (← lowerFrame frame path).1
  if isSurface source then
    let path := file.getD "<source>"
    let parsed ← Surface.parseModule path source
    return (← lowerGraph (Surface.ModuleGraph.single path source parsed)).unit
  parseCore source file

/-- Preserve logical package origins when relabeling an already admitted module. -/
def Files.moduleAt (files : Files) (path text : String) (origin : Option (String → String) := none) : Except String Module := do
  let (m,lowered) ← match files.frames[path]? with
    | some frame => do
      let (m,calls) ← lowerFrame frame path (files.frameImports.getD path {})
      pure (m,some calls)
    | none => do
      let m ← if let some linked := files.surfaceModules[path]? then pure (files.valueUnit path linked.unit)
        else if let some imports := files.frameImports[path]? then
          parseCore text (some path) imports files.preparedFrames[path]?
        else parse text (some path)
      pure (m,none)
  if let some env := files.frameImports[path]? then
    if origin.isNone || env.calls.fileScope.any (fun s => !s.opened.isEmpty) then
      let calls := match lowered with
        | some calls => calls
        | none =>
          if let some local_ := files.preparedFrames[path]? then env.calls.withLocals local_.scope.calls
          else env.calls
      for d in m.declarations do
        for ln in d.body do
          for target in Targets.ofInstruction ln.content do
            if let some reason := calls.missingImport? target origin.isNone then ln.problem reason
  let m := (files.names[path]?).elim m (·.link m)
  let m := {m with dependencies := files.dependencies[path]?.getD []}
  let some name := origin | return m
  let label := some (name path)
  -- An expanded instruction can belong to a template in another source file.
  let locate := fun (l : Line) => {l with file := if l.file == some path then label else l.file.map name}
  return {m with file := label, declarations := m.declarations.map fun d =>
    {d with header := locate d.header, body := d.body.map locate}}

/-- Schedule translations in source order. The collector can defer a
    diagnostic until its caller has checked that file's package boundary. -/
def Files.mapModules (files : Files) (origin : Option (String → String))
    (collect : String × String → Except String Module → Except String α) : Except String (List α) := do
  let rows ← Surface.orderedMap files.texts.toArray fun src =>
    collect src (files.moduleAt src.1 src.2 origin)
  return rows.toList

def Files.modules (files : Files) : Except String (List Module) :=
  files.mapModules none fun _ result => result

end Vive.Source
