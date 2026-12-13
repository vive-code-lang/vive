-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Headers
import Vive.Surface.Frame.Family
import Vive.Surface.Frame.Heads

/-! Read the declarations of one file. Both the import binder and the body
    reader use the same expansion, local names and located headers. -/
namespace Vive.Source

open Bodies (logicalHead)

/-- A candidate physical row that requests declaration or fragment expansion. -/
def familyHead (s : Substring) :=
  (Surface.Frame.hasCodeLookup s || Source.projectedCollection s || Bodies.selectsInstructions s ||
    Bodies.isNamespace s) || Surface.Frame.FamilyDirective.any s

/-- Plain files avoid signature collection. A logical procedure can call a
    later definition, so bind its frame before lowering its body. -/
def needsFrameImports (s : String) : Bool := Rows.any s fun row =>
  codesHead row || Headers.numericTableHead row || Headers.mapHead row ||
  logicalHead row || Headers.indentedHead row || familyHead row || Bodies.isHeaderDirective row

def expandFrame (file : Option String) (source : String) (families : Surface.Frame.TemplateScope := {})
    (codes : Surface.Frame.Codes := {}) : Except String (Option Surface.Frame.Expansion) :=
  if Rows.any source familyHead then do
    let expanded ← Surface.Frame.expandFamilies (file.getD "<source>") source families codes
    let localFamilyFile := file.filter fun path => !families.direct.fold (fun conflict _ family => conflict || family.file == path) false
    return expanded.map fun e => {e with localFamilyFile}
  else pure none

/-- Braced declarations are parsed before imports supply symbolic counts.
    Apply the dimension bindings without rebinding their published names. -/
def Module.bindCounts (m : Module) (types : Surface.Frame.TypeNames) : Module :=
  let sizes : Surface.Frame.TypeNames := {
    bindings := types.bindings.filter (fun key _ => key.startsWith (Surface.Frame.TypeNames.dimensionKey ""))}
  if sizes.isEmpty then m else {m with declarations := m.declarations.map (fun d => sizes.declaration d)}

/-- Already parsed module headers supply the same lexical information as the
    line-oriented declaration pass, including forward references. -/
def FrameInterface.ofModule (m : Module) (exportedOnly := false) : Except String FrameInterface := do
  let mut calls := {}
  let mut shapes := {}
  let mut tables := {}
  let mut codes : Surface.Frame.Codes := {}
  for d in m.declarations do
    if exportedOnly && !d.exported && ["codes","static"].contains d.words.head! then continue
    let mut d := d
    if d.header.words.head? == some "codes" then
      d ← Surface.Frame.CodeColumns.qualify d id
      let (updated,group) ← Surface.Frame.CodeColumns.declare codes d
      let _ ← Surface.Frame.CodeColumns.header group d id
      codes := updated
    calls := (calls.withType d).withImplementation d
    let labels := d.publicLabels
    if let some p ← labels.procedure? then
      let (name,c) ← Surface.Frame.Callable.ofProcedure labels.header p
      calls := if d.emptyValue?.isSome then calls.hide name d.header else calls.declare name c exportedOnly d.peer?
    if exportedOnly then
      shapes ← Headers.importShape shapes d
      if d.isPrivate then continue
    else shapes := shapes.declare d
    codes := (codes.includeTable d).includeVariant d.header
    for (name,kind) in ← Surface.Frame.CodeColumns.tables d do tables := tables.insert name kind
    if NumericTables.starts d.words then
      tables ← NumericTables.declare tables d
    else if let "table" :: n :: _ := d.words then
      unless tables.contains n do tables := Headers.addTable tables d.tableHeader
  return {calls,shapes,tables,codes}

/-- Include references as well as declarations when choosing private
    worker names. A forward call cannot acquire an implicit worker.
    All worker names begin with an underscore. Scan the expanded file
    only when elaboration first needs a worker. -/
private def workerNames (text : String) : Thunk (Std.HashSet String) := Thunk.mk fun _ => Id.run do
  let mut used : Std.HashSet String := {}
  let mut rest := text.toSubstring
  while !rest.isEmpty do
    let tail := rest.dropWhile (· != '_')
    if tail.isEmpty then break
    let word := tail.takeWhile (fun c => c.isAlphanum || c == '_')
    if tail.startPos == 0 || !(text.get (text.prev tail.startPos)).isAlphanum then
      used := used.insert word.toString
    rest := {tail with startPos := word.stopPos}
  return used

/-- Callers inherit the selected empty-value worker through the nominal grant. -/
def bindWorkers (text : String) (calls : Surface.Frame.Callables) : Surface.Frame.Callables := Id.run do
  let mut bound := {calls with reservedWorkers := workerNames text}
  for (ty,name) in calls.emptyOwners do
    let worker := bound.freshWorker name
    bound := {bound with emptyOwners := bound.emptyOwners.insert ty worker}
    bound := bound.hide worker calls.typeOrigins[ty]!.head!
  return bound

def frameHeaders (source : String) (file : Option String) (exportedOnly := false)
    (bindings : HeaderBindings := {}) (locate : Line → Line := id)
    (imported : Surface.Frame.Codes := {}) : Except String FrameSource := do
  let hidden := Comments.hidden source
  let ctx : Headers.Context := {bindings with file,exportedOnly,locate,hidden,imported}
  let out ← Rows.foldM source ctx.step {} ctx.initial
  let s := out.scope
  let calls := bindWorkers source s.calls
  let scope : FrameInterface := {calls,shapes := s.shapes,tables := s.tables,codes := s.codes}
  return {headers := out.headers,interfaces := out.interfaces,scope,privateTables := s.privateTables,
          privateCases := s.privateCases}

def expandedHeaders (source : String) (file : Option String) (exportsOnly : Bool)
    (bindings : HeaderBindings) (expanded : Except String (Option Surface.Frame.Expansion))
    (imported : Surface.Frame.Codes) : Except String FrameSource := do
  let expansion ← expanded
  let some e := expansion | return ← frameHeaders source file exportsOnly bindings id imported
  let parsed ← (frameHeaders e.source file exportsOnly (bindings.expanded e) id imported).mapError (e.locateError file)
  let calls := parsed.scope.calls.mapOrigins e.locate
  let codes := parsed.scope.codes.mapOrigins (locateDeclaration e)
  return {parsed with expansion, scope := {parsed.scope with calls,codes}}

def prepareFrame (source : String) (file : Option String)
    (families : Surface.Frame.TemplateScope) (exportsOnly := false)
    (bindings : HeaderBindings := {}) (codes : Surface.Frame.Codes := {}) : Except String FrameSource :=
  expandedHeaders source file exportsOnly bindings (expandFrame file source families codes) codes

end Vive.Source
