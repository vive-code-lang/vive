-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Headers
import Vive.Surface.Frame.Family

/-! Read the declarations of one file. Both the import binder and the body
    reader use the same expansion, local names and located headers. -/
namespace Vive.Source

open Bodies (logicalHead)

/-- A candidate physical row that requests declaration or fragment expansion. -/
def familyHead (s : Substring) :=
  (Surface.Frame.hasCodeLookup s || Source.projectedCollection s || Bodies.selectsInstructions s) || Surface.Frame.FamilyDirective.any s

/-- Plain files avoid signature collection. A logical procedure can call a
    later definition, so bind its frame before lowering its body. -/
def needsFrameImports (s : String) (includeValues := false) : Bool := Rows.any s fun row =>
  RowHead.begins row ["codes"] || Headers.numericTableHead row ||
  logicalHead row || Headers.indentedHead row || familyHead row || Bodies.isHeaderDirective row || (Braced.starts row &&
    (includeValues || lineTokens row == ["surface","frame","{"]))

def directRequest (text : String) (scope : Surface.Frame.TemplateScope) :=
  scope.published.rule?.isSome && Rows.any text Bodies.logicalHead &&
    Rows.any text (Surface.Frame.FamilyFragment.Direct.possible scope)

def expandFrame (file : Option String) (source : String) (families : Surface.Frame.TemplateScope := {})
    (codes : Surface.Frame.Codes := {}) : Except String (Option Surface.Frame.Expansion) :=
  if Rows.any source familyHead || directRequest source families then do
    let expanded ← Surface.Frame.expandFamilies (file.getD "<source>") source families codes
    let localFamilyFile := file.filter fun path => !families.direct.fold (fun conflict _ family => conflict || family.file == path) false
    return expanded.map fun e => {e with localFamilyFile}
  else pure none

/-- The lexical interface needed to elaborate a logical procedure. Types and
    call modes come from the same captured sources, including package replay. -/
structure FrameInterface where
  inputs? : Option InputTemplates := none
  calls : Surface.Frame.Callables := {}
  shapes : Surface.Frame.RecordShapes := {}
  tables : Surface.Frame.Tables := {}
  codes : Surface.Frame.Codes := {}
  families : Surface.Frame.DeclarationFamilies := {}
  published : Surface.Frame.PublishedTemplates := {}
  deriving Inhabited

def FrameInterface.templates (env : FrameInterface) : Surface.Frame.TemplateScope :=
  ⟨env.families,env.published⟩

/-- A published input group and a declaration family can share a name. -/
def templateName? (key : String) (d : Surface.Frame.DeclarationFamily) : Option String := do
  let name ← if d.inputs?.isSome then
      (key.dropPrefix? (Surface.Frame.Logical.publicKey "")).map Substring.toString
    else some key
  guard (Surface.validName name)
  return name

def FrameInterface.inputTemplates (env : FrameInterface) : Surface.Frame.TemplateScope :=
  env.inputs?.elim {} fun groups => groups.imports.extend groups.own

def FrameInterface.ownInputs (env : FrameInterface) : Surface.Frame.DeclarationFamilies :=
  env.inputs?.elim {} (·.own)

def FrameInterface.importFields (env provider : FrameInterface) : FrameInterface :=
  {inputs? := env.inputs?, calls := env.calls,
   codes := env.codes.includeDirect provider.codes,
   shapes := env.shapes.includeDirect provider.shapes,
   tables := provider.tables.fold (fun m n rows => m.insert n rows) env.tables,
   families := env.families.union provider.families,
   published := env.published}

def FrameInterface.includeProvider (env provider : FrameInterface) : FrameInterface :=
  let calls := env.calls.withLocals provider.calls
  let env := env.importFields provider
  {env with calls, shapes := env.shapes.withChildNames (calls.childNames provider.calls)}

/-- Already parsed module headers supply the same lexical information as the
    line-oriented declaration pass, including forward references. -/
def FrameInterface.ofModule (m : Module) (exportedOnly := false) : Except String FrameInterface := do
  let mut calls := {}
  let mut shapes := {}
  let mut tables := {}
  let mut codes : Surface.Frame.Codes := {}
  for d in m.declarations do
    let mut d := d
    if d.header.words.head? == some "codes" then
      d ← Surface.Frame.CodeColumns.qualify d id
      let (updated,group) ← Surface.Frame.CodeColumns.declare codes d
      let _ ← Surface.Frame.CodeColumns.header group d id
      codes := updated
    calls := (calls.withType d).withImplementation d
    if let some p ← d.procedure? then
      let (name,c) ← Surface.Frame.Callable.ofProcedure d.header p
      calls := calls.declare name c exportedOnly d.peer?
    if exportedOnly then
      shapes ← Headers.importShape shapes d
      if d.isPrivate then continue
    else shapes := shapes.declare d
    codes := (codes.includeTable d).includeVariant d.header
    for (name,kind) in ← Surface.Frame.CodeColumns.tables d do tables := tables.insert name kind
    if NumericTables.starts d.words then
      tables ← NumericTables.declare tables d
    else if let ["table",n,_] := d.words then
      unless tables.contains n do tables := NumericTables.bind tables d
  return {calls,shapes,tables,codes}

/-- The logical declarations and their bodies share an expansion and line
    numbering. Keep their parsed headers until the bodies have been lowered. -/
structure FrameSource where
  localNames : LocalNames.Scope := {}
  expansion : Option Surface.Frame.Expansion := none
  headers : Bodies.Headers := {}
  interfaces : Bodies.Interfaces := {}
  scope : FrameInterface := {}
  privateTables : Surface.Frame.Tables := {}
  privateCases : Surface.Frame.Codes := {}
  deriving Inhabited

/-- Only the defining file can name its private cases. Imported interfaces
    and archived module headers expose the public families. -/
def FrameSource.localScope (s : FrameSource) : FrameInterface :=
  if s.privateCases.direct.isEmpty then s.scope
  else {s.scope with codes := s.privateCases.includeDirect s.scope.codes}

def frameHeaders (source : String) (file : Option String) (exportedOnly := false)
    (bindings : HeaderBindings := {}) (locate : Line → Line := id)
    (imported : Surface.Frame.Codes := {}) : Except String FrameSource := do
  let hidden := Comments.hidden source
  let localNames ← LocalNames.read file source hidden bindings.types
  let types := bindings.types.insertMany localNames.types
  let ctx : Headers.Context := {bindings with file,exportedOnly,types,owned := localNames.owned,locate,hidden,imported}
  let out ← Rows.foldM source ctx.step {} ctx.initial
  let s := out.scope
  let calls := {s.calls with nominals := localNames.types, localTargets := localNames.targets}
  let scope : FrameInterface := {calls,shapes := s.shapes,tables := s.tables,codes := s.codes}
  return {localNames, headers := out.headers,interfaces := out.interfaces,scope,privateTables := s.privateTables,
          privateCases := s.privateCases}

/-- Map locations in expanded source back to the originating file or template. -/
def locateDeclaration (expanded : Surface.Frame.Expansion) (d : Declaration) : Declaration :=
  let locate := expanded.locate
  let template := (expanded.site? d.header.number).bind (·.file)
  {d with header := locate d.header, body := d.body.map locate,
          localHeader? := if template.isNone || template == expanded.localFamilyFile then d.localHeader? else none}

def expandedHeaders (source : String) (file : Option String) (exportsOnly : Bool)
    (bindings : HeaderBindings) (expanded : Except String (Option Surface.Frame.Expansion))
    (imported : Surface.Frame.Codes) : Except String FrameSource := do
  let expansion ← expanded
  let some e := expansion | return ← frameHeaders source file exportsOnly bindings id imported
  let parsed ← (frameHeaders e.source file exportsOnly bindings id imported).mapError (e.locateError file)
  let calls := parsed.scope.calls.mapOrigins e.locate
  let codes := parsed.scope.codes.mapOrigins (locateDeclaration e)
  return {parsed with expansion, scope := {parsed.scope with calls,codes}}

def prepareFrame (source : String) (file : Option String)
    (families : Surface.Frame.TemplateScope) (exportsOnly := false)
    (bindings : HeaderBindings := {}) (codes : Surface.Frame.Codes := {}) : Except String FrameSource :=
  expandedHeaders source file exportsOnly bindings (expandFrame file source families codes) codes

private def FrameInterface.permit (env : Thunk (Option FrameInterface)) : Surface.Frame.StatementRule :=
  fun qualifier name => env.get.any fun e => e.calls.permitsFragment e.shapes qualifier name

def FrameInterface.bodyTemplates (imports : FrameInterface) (source : String) (file : Option String) :=
  let templates := imports.templates
  let env := Thunk.mk fun _ =>
    (prepareFrame source file templates false {inputs? := imports.inputs?} imports.codes).toOption.map fun prepared =>
      let scope := imports.includeProvider prepared.localScope
      {scope with calls := scope.calls.indexProviders}
  templates.withRule (some (FrameInterface.permit env))

def isSurface (text : String) := Surface.Preamble.value text

/-- Recognize physical and indented declarations. Incomplete scalar input
    still belongs to the scalar parser for source-local diagnostics. -/
def isPhysicalSource (text : String) : Bool :=
  Surface.Frame.isModule text || (!isSurface text && Rows.any text fun row =>
    logicalHead row || Headers.indentedHead row || familyHead row || (row.trimRight.toString.endsWith ".vive") ||
    fileGroupDirective row || Bodies.isPlaceDeclaration row || Bodies.isHeaderDirective row ||
    Headers.physicalHeads.any (RowHead.begins row))

end Vive.Source
