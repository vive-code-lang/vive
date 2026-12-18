-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Names
import Vive.Core.DropEffects
import Vive.Core.Requirements.Predicate
import Vive.Core.TypeLayout
import Vive.Source.Module.Files
import Vive.Surface.Driver.CallJson

namespace Vive.Compiler
open Lean

/-- Reachable type applications that influence argument inference. -/
structure WrittenTypes where
  edges : Source.Reachable.Imports
  facts : Std.HashMap String (String × Json) := {}
  relevant : Std.HashSet String := {}
  read? : String → Option Core.Ty := fun _ => none

def WrittenTypes.addTo (info : WrittenTypes) (key : String) (row : Json) : Json :=
  (info.facts[key]?).elim row fun (k,v) => row.setObjVal! k v

private def writtenFields (r : Core.Declarations.Nominal) (shape : Surface.Frame.RecordShape) :=
  let fields := r.fields.filterMap fun f => (shape.field? f.name).map (f.name,·)
  let cases := r.alternatives.flatMap fun (tag,ts) =>
    if ts.isEmpty then [] else
      ((shape.case? tag).getD []).map fun (k,t) => (tag ++ "." ++ k,t)
  fields ++ cases

/-- Public aliases carry a supplier even when their storage types agree.
    Follow a private alias to its effective public operands. -/
def writtenTypes (declared : List Core.Declarations.Nominal) (calls : Surface.Frame.Callables)
    (shapes : Thunk Surface.Frame.RecordShapes) (exports : Thunk (List Source.FileExports))
    (name : String → String := id) : WrittenTypes := Id.run do
  let mut edges := Core.Declarations.typeEdges declared
  if calls.aliases.isEmpty then return {edges}
  let scope := calls.typeScope
  let visible := Std.HashSet.ofList (exports.get.flatMap (·.nominals.values))
  -- A constructor that erases a type parameter can still drive caller
  -- inference. A private relay that passes the parameter on can be opened.
  let relevant := scope.foldAliases (fun (ns : Std.HashSet String) key (ps,body) =>
    if visible.contains key then ns.insert key else if ps.isEmpty then ns else
      let projection? := calls.aliasScope.bind fun s => s.projected.get[key]?
      let rhs := projection?.elim body (·.direct)
      if ps.any (fun p => !rhs.anyTerm (· == .var p)) then ns.insert key else ns) {}
  if relevant.isEmpty then return {edges}
  let effective := Surface.Frame.AliasScope.publicTy calls.aliasScope relevant.contains
  let raw := fun params text => (Surface.Frame.writtenType (.pure (.ok scope)) params text).toOption
  let read := fun params text => (raw params text).map effective
  let exposed := fun (refs : List String) =>
    refs ++ Core.Declarations.typeReferences (refs.filterMap fun n => (scope.alias? n).map Prod.snd)
  let spell := fun t : Core.Ty => name t.spelling
  let mut facts := {}
  let mut relays : Source.Reachable.Imports := {}
  for line in calls.aliases do
    let ["type",lhs,"=",rhs] := line.words | continue
    let key := Source.Targets.name lhs
    let some (params,_) := scope.alias? key | continue
    let some ty := raw params rhs | continue
    if let .named n [] := ty then
      unless relevant.contains n do
        relays := relays.alter n fun names => some (key :: names.getD [])
        continue
    let ty := effective ty
    let refs := Core.Declarations.typeReferences [ty]
    if refs.any relevant.contains then
      edges := edges.insert key (exposed refs)
      facts := facts.insert key ("target",toJson (spell ty))
  -- A private relay inherits the same target and dependencies as its source.
  for (key,fact) in facts do
    let some names := relays[key]? | continue
    for n in Source.Reachable.visit relays {} names do
      edges := edges.insert n edges[key]!
      facts := facts.insert n fact
  for r in declared do
    let some shape := shapes.get.lookup? r.name | continue
    let mut fields := []
    for (t,names) in Analysis.groupRows (writtenFields r shape) Prod.swap do
      let some ty := read r.params t | continue
      let refs := Core.Declarations.typeReferences [ty]
      if refs.any relevant.contains then
        let value := toJson (spell ty)
        for k in names do fields := (k,value) :: fields
        edges := edges.insert r.name (exposed refs ++ edges.getD r.name [])
    unless fields.isEmpty do facts := facts.insert r.name ("fieldTypes",Json.mkObj fields)
  return {edges,facts,relevant,read? := read []}

/-- A client can name the exposed fields and every declared state.
    Ordinals describe the storage without revealing private field names. -/
def frameLayout (f : FrameSyntax.Frame) (spell : String → String) (owner? : Option String) : Json :=
  let fields := f.fields.zipIdx
  let width := fields.length
  let positions (names : List String) := Analysis.withMembers width names fun live =>
    fields.filter fun (field,_) => live field.name
  let exposed := (positions f.exposed).map fun (field,n) => (field.name,toJson n)
  let states := f.states.map fun (name,live) => (name,toJson ((positions live).map Prod.snd))
  let slots := f.fields.map fun field => field.type.elim "vacant" spell
  let row := Json.mkObj [("slots",toJson slots),("exposed",Json.mkObj exposed),("states",Json.mkObj states)]
  owner?.elim row fun owner => row.setObjVal! "brand" (Json.mkObj [("owner",.str owner),("frame",.str f.name)])

structure FrameNames where
  layouts : Std.HashMap String FrameSyntax.Frame := {}
  exported : List String := []
  labels : Source.Symbols := {}
  sites : Std.HashMap String Source.Symbols := {}

/-- Every spelling of a public layout is selectable. Pick one for signatures. -/
def namedFrames (files : Source.Files) (modules : List Source.Module)
    (exports : Source.Symbols) (labels : Source.Symbols := {}) : Except String FrameNames := do
  let bound := files.texts.head?.bind fun src => files.frameImports[src.1]?
  let frames ← match bound with
    | some imports => pure imports.calls.frames
    | none => pure (Analysis.toMap (← Frontend.Layouts.frames modules) fun f => (f.key,f))
  if frames.isEmpty then return {}
  let visible := exports.filter fun _ key => frames.contains key
  let mut names := labels.insertMany (Source.preferredNames visible)
  let mut layouts := visible.map fun _ key => frames[key]!
  for (key,f) in frames do
    if !names.contains key then
      let dir := (System.FilePath.mk files.texts.head!.1).parent.getD "."
      let owner := if files.names.contains f.origin then Source.relativeImport f.origin dir else f.origin
      names := names.insert key (if key == f.name then key else owner ++ "::" ++ f.name)
    layouts := layouts.insert names[key]! f
  let sites := Analysis.toMap modules fun m =>
    (m.file.getD "",Std.HashMap.ofList m.frameNames)
  return ⟨layouts,visible.keys,names,sites⟩

/-- A generated worker belongs to the instantiating module. Its diagnostic
    header site can still point into the family that declared it. -/
def FrameNames.display (v : FrameNames) (file : String) (d : Source.Declaration) : Source.Declaration :=
  let labels := v.sites.getD file {}
  if v.layouts.isEmpty then d else
  {d with procedure := d.procedure.map fun p => {p with frame := (p.frame.bindFrames labels).bindFrames v.labels}}

private def FrameNames.group? (v : FrameNames) (token : String) :=
  let name := token.drop 1
  if v.layouts.contains name then some name else (Identifier.qualified name).map Prod.fst

private def FrameNames.captured? (v : FrameNames) (root : String) :=
  if Source.hasMarker root '%' then v.group? (Source.frameMarker v.labels root) else none

private def layoutTypes (f : FrameSyntax.Frame) :=
  f.fields.filterMap fun x => x.type.filter fun ty => (Core.TypeExpr.builtinAtom ty).isNone

/-- Follow a published layout key or a signature's frame marker to its slot types. -/
def FrameNames.slotTypes (v : FrameNames) (roots : List String) : List String :=
  if v.layouts.isEmpty then [] else
    let keys := roots.filterMap fun n =>
      let key := (v.captured? n).getD (v.labels.getD n n)
      if v.layouts.contains key then some key else none
    (Std.HashSet.ofList keys).toList.flatMap fun k => layoutTypes v.layouts[k]!

/-- A procedure view follows its own storage. A module also publishes unused layouts. -/
def FrameNames.section (v : FrameNames) (entries : List Source.Declaration) (roots : List String)
    (whole := true) (spell : String → String := id) (name : String → String := id)
    (owner? : FrameSyntax.Frame → Option String := fun _ => none) : List (String × Json) × List String := Id.run do
  if v.layouts.isEmpty then return ([],[])
  let captured := roots.filterMap v.captured?
  let used := entries.flatMap fun d => d.procedure.get!.frame.entry.filterMap fun
    | .group token => v.group? token
    | .slot slot => slot.brand.map (·.frame)
    | .capability _ => none
  let selected := Std.HashSet.ofList ((if whole then v.exported else []) ++ captured ++ used)
  let rows := selected.toList.filterMap fun n => v.layouts[n]?.map (n,·)
  if rows.isEmpty then return ([],[])
  let facts := rows.map fun (key,f) => (name key,frameLayout f spell (owner? f))
  let slots := rows.flatMap fun (_,f) => layoutTypes f
  return ([("frames",Json.mkObj facts)],slots)

/-- The grant itself is public even when no override is readable. -/
def publicEmptyValue? (r : Core.Record) := r.emptyValue?.map fun overrides =>
  if r.openCases then overrides else overrides.filter fun field => r.canReadFieldFrom none field.1

/-- Expose the operations a client can still perform on hidden storage.
    Each operation requires the same permission on the listed parameters. -/
def nominalPermissions (records : List Core.Record) (r : Core.Record) : Json :=
  let ty := Core.Ty.named r.name (r.params.map .var)
  let props : List Core.Requirements.Property :=
    [.duplicate, .forget, .dispose, .mobile, .sharedElement, .key, .order]
  let uses := props.filterMap fun prop => do
    let needed ← prop.parameters (r :: records) ty
    return (prop.name,toJson (r.params.filter needed.contains))
  let layout := (Core.TypeLayout.parameters? records r).map fun params => ("layout",toJson params)
  Json.mkObj (layout.toList ++ uses)

/-- Report the effective disposal contract without naming private storage. -/
def disposalFacts (h : Core.DropEffects.Headers) (r : Core.Record) (row : Json) : Json :=
  (h.parameters? r).elim row fun params => row.setObjVal! "dropClobbersFP" (toJson params)

def staticTableShape (d : Source.Declaration) (name : String) : Json :=
  Json.mkObj [("name",.str name),("columns",toJson d.body[0]!.words.length),("length",toJson d.body.size),
    ("rows",toJson (d.body.map (·.words)))]

/-- Each word is a canonical decimal string, including encoded floating-point values. -/
def indexedCells (ty : String) (words : Array String) : Json :=
  Json.mkObj [("type",.str ty),("length",toJson words.size),("cells",toJson words)]

def packetFields (fields : Core.PackedFields) : Json := Json.mkObj <| fields.toList.map fun (name,f) =>
  let info := Json.mkObj [("layout",toJson f.format.spelling)]
  (name,f.offset.elim info fun n => info.setObjVal! "offsetBytes" (Surface.Driver.integerJson n))

/-- Read a linked declaration. Lexical code groups still have unevaluated cells. -/
def codeFamily (supplier : String) (d : Source.Declaration) : Except String Json := do
  let columns := Surface.Frame.CodeColumns.schema? d
  let group ← Surface.Frame.CodeGroup.read d columns.isSome
  let members := group.members.map fun (name,value) =>
    Json.mkObj [("name",.str name),("value",Surface.Driver.integerJson value)]
  let info := Json.mkObj [("catalog",.str supplier),("members",.arr members)]
  let some fields := columns | return info
  let cells := (d.body.extract 1 d.body.size).map (·.words.tail)
  return (info.setObjVal! "columns" (toJson fields)).setObjVal! "cells" (toJson cells)

end Vive.Compiler
