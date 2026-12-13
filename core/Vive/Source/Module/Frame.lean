-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Fresh
import Vive.Source.Headers
import Vive.Surface.Frame.Family
import Vive.Surface.Frame.Heads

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
  codesHead row || Headers.numericTableHead row ||
  logicalHead row || Headers.indentedHead row || familyHead row || Bodies.isHeaderDirective row || (Braced.starts row &&
    (includeValues || lineTokens row == ["surface","frame","{"]))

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
    if let some p ← d.procedure? then
      let (name,c) ← Surface.Frame.Callable.ofProcedure d.header p
      calls := if d.emptyValue?.isSome then calls.hide name d.header else calls.declare name c exportedOnly d.peer?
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

/-- Choose helper symbols in the defining file, after all authored names
    are known. Callers inherit the choice through the nominal grant. -/
def bindFactories (calls : Surface.Frame.Callables) : Surface.Frame.Callables := Id.run do
  if calls.emptyOwners.isEmpty then return calls
  let mut used := Std.HashSet.ofList (calls.own.keys ++ calls.hidden.keys)
  let mut bound := calls
  for (ty,name) in calls.emptyOwners do
    let worker := Identifier.fresh used.inner '_' name
    bound := {bound with emptyOwners := bound.emptyOwners.insert ty worker}
    bound := bound.hide worker calls.typeOrigins[ty]!.head!
    used := used.insert worker
  return bound

def frameHeaders (source : String) (file : Option String) (exportedOnly := false)
    (bindings : HeaderBindings := {}) (locate : Line → Line := id)
    (imported : Surface.Frame.Codes := {}) : Except String FrameSource := do
  let hidden := Comments.hidden source
  let localNames ← LocalNames.read file source hidden bindings.types
  let types := bindings.types.insertMany localNames.types
  let ctx : Headers.Context := {bindings with file,exportedOnly,types,owned := localNames.owned,locate,hidden,imported}
  let out ← Rows.foldM source ctx.step {} ctx.initial
  let s := out.scope
  let calls := {bindFactories s.calls with nominals := localNames.types, localTargets := localNames.targets}
  let scope : FrameInterface := {calls,shapes := s.shapes,tables := s.tables,codes := s.codes}
  return {localNames, headers := out.headers,interfaces := out.interfaces,scope,privateTables := s.privateTables,
          privateCases := s.privateCases}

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

def isSurface (text : String) := Surface.Preamble.value text

/-- Recognize physical and indented declarations. Incomplete scalar input
    still belongs to the scalar parser for source-local diagnostics. -/
def isPhysicalSource (text : String) : Bool :=
  Surface.Frame.isModule text || (!isSurface text && Rows.any text fun row =>
    logicalHead row || Headers.indentedHead row || familyHead row ||
    (RowHead.begins row ["import"] && !(lineTokens row).any (·.endsWith ";")) ||
    fileGroupDirective row || Bodies.isPlaceDeclaration row || Bodies.isHeaderDirective row ||
    Headers.physicalHeads.any (RowHead.begins row))

end Vive.Source
