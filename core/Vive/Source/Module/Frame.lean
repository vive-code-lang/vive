-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Headers
import Vive.Surface.Frame.Family

/-! Read the declarations of one file. Both the import binder and the body
    reader use the same expansion, local names and located headers. -/
namespace Vive.Source

/-- A candidate physical row that requests declaration or fragment expansion. -/
def familyHead (s : Substring) :=
  (Surface.Frame.hasCodeLookup s || Source.projectedCollection s || Bodies.selectsInstructions s ||
    Bodies.isNamespace s) || Surface.Frame.FamilyDirective.any s

/-- A physical declaration can use the same annotated slot types as roles.
    Collect those spellings before publishing imported or standalone frames. -/
def Headers.Head.annotated (head : Headers.Head) :=
  let row := head.source
  if head.slots then Surface.Frame.TypeNames.hasSlotNotation row ||
    ((RowHead.after? head.bare "method").isSome && Rows.nesting row 0 != 0)
  else Headers.annotatedBinding row

/-- Plain files avoid signature collection. A logical procedure can call a
    later definition, so bind its frame before lowering its body. -/
def needsFrameImports (s : String) : Bool := Rows.any s fun row =>
  (Rows.topLevel row &&
    (let head := Headers.Head.read row
     RowHead.anyWord head.bare ["codes","table","map"] || head.logical || head.annotated ||
       Headers.indentedHead row || Bodies.isHeaderDirective row)) ||
    Headers.annotatedOperands row || familyHead row

def expandFrame (file : Option String) (source : String) (families : Surface.Frame.TemplateScope := {})
    (codes : Surface.Frame.Codes := {}) (providers : Surface.Frame.Collection.Providers := {}) :
    Except String (Option Surface.Frame.Expansion) :=
  if Rows.any source familyHead then do
    let expanded ← Surface.Frame.expandFamilies (file.getD "<source>") source families codes providers
    let localFamilyFile := file.filter fun path => !families.direct.fold (fun conflict _ family => conflict || family.file == path) false
    return expanded.map fun e => {e with localFamilyFile}
  else pure none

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
  for (ty,worker) in calls.emptyOwners do
    bound := bound.hide worker calls.typeOrigins[ty]!.head!
  return bound

def headerContext (file : Option String) (exportedOnly : Bool) (bindings : HeaderBindings)
    (locate : Line → Line := id) (imported : Surface.Frame.Codes := {}) : Headers.Context :=
  let typeName? := bindings.typeName? <|> Surface.Frame.Dimension.pending? bindings.types
  {bindings with file,exportedOnly,locate,imported,typeName?}

def Headers.Context.finish (ctx : Headers.Context) (source : String) (out : Headers.State) : FrameSource :=
  let s := out.scope
  let calls := bindWorkers source s.calls
  let frames := Std.HashMap.ofList (s.frames.rev.map fun f =>
    let key := ctx.types.getD f.name f.name
    (key,{f with key}))
  let scope : FrameInterface := {calls := {calls with frames},shapes := s.shapes,tables := s.tables,codes := s.codes}
  {headers := out.headers,inferred := out.inferred,interfaces := out.interfaces,scope,privateTables := s.privateTables,
   privateCases := s.privateCases,implementations := s.implementations,procedures := s.procedures}

def frameHeaders (source : String) (file : Option String) (exportedOnly := false)
    (bindings : HeaderBindings := {}) (locate : Line → Line := id)
    (imported : Surface.Frame.Codes := {}) : Except String FrameSource := do
  let ctx := headerContext file exportedOnly bindings locate imported
  return ctx.finish source (← Rows.foldM source ctx.step {} ctx.initial)

def expandedHeaders (source : String) (file : Option String) (exportsOnly : Bool)
    (bindings : HeaderBindings) (expanded : Except String (Option Surface.Frame.Expansion))
    (imported : Surface.Frame.Codes) : Except String FrameSource := do
  let expansion ← expanded
  let some e := expansion | return ← frameHeaders source file exportsOnly bindings id imported
  let parsed ← (frameHeaders e.source file exportsOnly (bindings.expanded e) id imported).mapError (e.locateError file)
  let calls := parsed.scope.calls.mapOrigins e
  let codes := parsed.scope.codes.mapOrigins (locateDeclaration e)
  return {parsed with expansion,scope := {parsed.scope with calls,codes}}

def prepareFrame (source : String) (file : Option String)
    (families : Surface.Frame.TemplateScope) (exportsOnly := false)
    (bindings : HeaderBindings := {}) (codes : Surface.Frame.Codes := {}) : Except String FrameSource :=
  expandedHeaders source file exportsOnly bindings (expandFrame file source families codes) codes

end Vive.Source
