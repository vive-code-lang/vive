-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FrameInterface
import Vive.Source.LocalNames
import Vive.Source.Bodies.Dispatch

namespace Vive.Source

abbrev Issuers := Std.HashMap String (String × Nat)

/-- A type and a code family can have the same name and different issuers. -/
structure Issued where
  nominal : Issuers := {}
  codes : Issuers := {}
  tables : Issuers := {}
  deriving Inhabited

abbrev FamilyRoles := Std.HashMap (String × Nat) (Except String Surface.Frame.PlaceTypes)

/-- Names and expansion sites available while reading file headers. -/
structure HeaderBindings where
  types : Surface.Frame.TypeNames := {}
  inputs? : Option InputTemplates := none
  sites : Array Surface.Frame.RowOrigin := #[]
  issued : Issued := {}
  providers : String → Surface.Frame.TypeNames := fun _ => {}
  books : String → Surface.Frame.Codes := fun _ => {}
  typeName? : Option Surface.TypeLookup := none
  roles : Thunk FamilyRoles := .pure {}

instance : Inhabited HeaderBindings := ⟨{}⟩

instance : Coe Surface.Frame.TypeNames HeaderBindings := ⟨fun types => {types}⟩

private def HeaderBindings.declaredRoles (b : HeaderBindings) (path : String)
    (roles : Surface.Frame.RoleDirectives) : Except String Surface.Frame.PlaceTypes := do
  let defining := b.providers path
  let typeName? := some (Surface.Frame.Dimension.declared (b.books path) fun _ name => defining.literal? b.types name)
  let mut defaults : Surface.Frame.PlaceTypes := {}
  for (line,text) in roles do
    let tokens ← Surface.lex path text line
    let read := if tokens[0]!.text == "places" then Surface.Frame.Logical.placeDefaults else Surface.Frame.Logical.signatureDefaults
    defaults := (← Surface.Pass.finish (read defaults) {path,tokens,typeName?}).1
  return defaults.enter

/-- The definition owns omitted types and edit permissions. Ordinary
    nested groups inherit them and may shadow each role once. -/
def HeaderBindings.enter (b : HeaderBindings) (group : Surface.Frame.GroupBoundary)
    (outer : Surface.Frame.PlaceTypes) : Except String Surface.Frame.PlaceTypes := do
  let .family _ origin roles := group | return outer.enter
  if roles.isEmpty then return {groups := outer.groups}
  let defaults ← match b.roles.get[origin]? with
    | some saved => saved
    | none => b.declaredRoles origin.1 roles
  return {defaults with groups := outer.groups}

/-- A generated header can refer forward to a type in its own instance. -/
def HeaderBindings.expanded (b : HeaderBindings) (e : Surface.Frame.Expansion) :=
  let resolve := Surface.Frame.Dimension.lookup b.types fun site name => do
    let some owner := (e.site? site.sourceLine).bind (·.owner? site.sourceColumn) | return name
    if let some i := owner.instance? then
      if let some key := b.types.nominal? name then
        if b.issued.nominal[name]? == some (owner.file,i) then return key
    (b.providers owner.file).literal? b.types name
  let roles := Thunk.mk fun _ => e.sites.foldl (init := ({} : FamilyRoles)) fun known site =>
    match site.boundary with
    | .family _ origin rows =>
      if rows.isEmpty || known.contains origin then known else known.insert origin (b.declaredRoles origin.1 rows)
    | _ => known
  {b with sites := e.sites, typeName? := some resolve,roles}

/-- The logical declarations and their bodies share an expansion and line
    numbering. Keep their parsed headers until the bodies have been lowered. -/
structure FrameSource where
  expansion : Option Surface.Frame.Expansion := none
  headers : Bodies.Headers := {}
  inferred : List Nat := []
  interfaces : Bodies.Interfaces := {}
  scope : FrameInterface := {}
  privateTables : Surface.Frame.Tables := {}
  privateCases : Surface.Frame.Codes := {}
  deriving Inhabited

/-- The defining file sees complete layouts before lowering any body.
    Its published interface still carries only the fields a client may use. -/
def FrameSource.localScope (s : FrameSource) : FrameInterface :=
  let shapes := s.interfaces.fold (fun shapes _ (_,_,ds) =>
    ds.foldl (fun layouts d =>
      let (hidden,_,words) := recordModifiers d.header.words
      if hidden || words.head? == some "resource" then layouts.declare d else layouts) shapes) s.scope.shapes
  let codes := if s.privateCases.direct.isEmpty && s.privateCases.staticTables.isEmpty then s.scope.codes
    else s.privateCases.includeDirect s.scope.codes
  {s.scope with shapes,codes}

end Vive.Source
