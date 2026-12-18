-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FrameInterface
import Vive.Source.LocalNames
import Vive.Source.Bodies.Dispatch

namespace Vive.Source

/-- A sibling belongs to the family that wrote the declaration, even
    when a caller supplies its keyword. -/
def issuedDeclarations (e : Surface.Frame.Expansion) (declared : LocalNames.Inventory)
    (initial : Issued := {}) (offset := 0) : Issued :=
  let add := fun (out : Issuers) (n,_,row) =>
    let line := (row : Rows.HeaderRow).number
    match e.site? line with
    | none => out
    | some site =>
      let call? := site.file.bind fun file => site.instance?.map (file,·)
      if call?.isNone then out else out.insert n ⟨call?,offset+line⟩
  {nominal := declared.nominal.foldl add initial.nominal, codes := declared.codes.foldl add initial.codes,
   tables := declared.tables.foldl add initial.tables}

abbrev FamilyRoles := Std.HashMap (String × Nat) (Thunk (Except String Surface.Frame.PlaceTypes))

/-- Names and expansion sites available while reading file headers. -/
structure HeaderBindings where
  types : Surface.Frame.TypeNames := {}
  catalogNames : FileExports := {}
  inputs? : Option InputTemplates := none
  sites : Array Surface.Frame.RowOrigin := #[]
  localFamilyFile : Option String := none
  issued : Issued := {}
  offset : Nat := 0
  providers : String → Surface.Frame.TypeNames := fun _ => {}
  books : String → Surface.Frame.Codes := fun _ => {}
  typeName? : Option Surface.TypeLookup := none
  roles : Thunk FamilyRoles := .pure {}

instance : Inhabited HeaderBindings := ⟨{}⟩

instance : Coe Surface.Frame.TypeNames HeaderBindings := ⟨fun types => {types}⟩

def HeaderBindings.roleTypes (b : HeaderBindings) (declared : String → Bool := fun _ => false) :=
  let route := b.typeName?.getD (Surface.Frame.Dimension.lookup b.types fun _ n => some n)
  let known := if b.types.bindings.isEmpty && b.inputs?.isNone then declared else b.types.bindings.contains
  some (Surface.Frame.sharedTypes known route)

def HeaderBindings.declaredRoles (b : HeaderBindings) (path : String)
    (roles : Surface.Frame.RoleDirectives) : Except String Surface.Frame.PlaceTypes := do
  let defining := b.providers path
  let resolve := Surface.Frame.Dimension.declared (b.books path) fun _ name => defining.literal? b.types name
  let typeName? := some (Surface.Frame.sharedTypes defining.bindings.contains {resolve with counts := Except.ok})
  let mut defaults : Surface.Frame.PlaceTypes := {}
  for (line,text) in roles do
    let tokens ← Surface.lex path text line
    let tokens := (← Surface.SyntaxResult.inFile path (resolve.counts tokens.toList)).toArray
    let read := if tokens[0]!.text == "places" then Surface.Frame.Logical.placeDefaults else Surface.Frame.Logical.signatureDefaults
    defaults := (← Surface.Pass.finish (read defaults) {path,tokens,typeName?}).1
  return defaults.enter

def signatureOrigin? (sites : Array Surface.Frame.RowOrigin) (family? : Option (String × Nat))
    (name : Surface.Site) (candidate : Option Surface.Site) : Option (String × Nat) := do
  let owner ← sites[name.sourceLine-1]?.bind (·.owner? name.sourceColumn)
  if let some fragment := owner.inputs? then return fragment.definition
  let origin ← family?
  guard (owner.file == origin.1)
  if let some sibling := candidate.bind fun s => sites[s.sourceLine-1]? then
    guard (sibling.file != some owner.file || sibling.instance? != owner.instance?)
  return origin

def HeaderBindings.issuer? (b : HeaderBindings) (family? : Option (String × Nat)) (path : String) :
    Option Surface.Frame.IssuedSignatures := do
  let origin? := signatureOrigin? b.sites family?
  let roles? := fun owner => (b.roles.get[owner]?).map fun d => d.get.map (·.toHeaderRoles)
  if let some inputs := b.inputs? then return ⟨origin?,inputs.signature?,roles?⟩
  guard (!b.sites.isEmpty)
  -- Standalone text has no import index. Its local table already holds
  -- the defaults of signatures declared before this template.
  let route := fun name candidate => do
    let origin ← origin? name candidate
    if path == origin.1 then
      if let some site := candidate.bind fun s => b.sites[s.sourceLine-1]? then
        let line := site.instance?.elim site.number (·.line)
        guard (line+1 >= origin.2)
    return origin
  return ⟨route,(fun _ _ => none),roles?⟩

/-- The definition owns omitted types and edit permissions. Ordinary
    nested groups inherit them and may shadow each role once. -/
def HeaderBindings.enter (b : HeaderBindings) (group : Surface.Frame.GroupBoundary)
    (outer : Surface.Frame.PlaceTypes) (path := "<source>") : Except String Surface.Frame.PlaceTypes := do
  let .family _ origin roles := group | return outer.enter
  let defaults ← if roles.isEmpty then pure {} else match b.roles.get[origin]? with
    | some saved => saved.get
    | none => b.declaredRoles origin.1 roles
  -- Provider keys are already qualified. A selected role can still name
  -- a declaration in the file receiving this instance.
  return {defaults with groups := outer.groups,issuer? := b.issuer? (some origin) path,lexical? := b.typeName?,nominals := b.types.bindings}

/-- A spread selects a catalog where its name was supplied. A generated
    sibling is in the current file even when its name is template text. -/
def HeaderBindings.spread? (b : HeaderBindings) (file : Option String) (site : Surface.Site) (name : String) :
    Option Surface.Frame.Codes := do
  let owner ← b.sites[site.sourceLine-1]?.bind (·.owner? site.sourceColumn)
  -- The completed file cannot supply its own future output as a lexical import.
  let before := if file == some owner.file then none else some (b.offset + site.sourceLine)
  if b.issued.codes.owns owner name before || b.issued.tables.owns owner name before then none
  else some (b.books owner.file)

def HeaderBindings.expanded (b : HeaderBindings) (e : Surface.Frame.Expansion) :=
  let scope? := fun (site : Surface.Site) => do
    let owner ← (e.site? site.sourceLine).bind (·.owner? site.sourceColumn)
    return fun name => if b.issued.nominal.owns owner name then b.types else b.providers owner.file
  let defining? := fun site name => (scope? site).map (· name)
  let frameNames? := fun site => (scope? site).map fun scope name => (scope name).lookup? name
  let resolve := Surface.Frame.Dimension.lookup b.types fun site name =>
    (defining? site name).elim (some name) (·.literal? b.types name)
  let parameter := Surface.Frame.bindParameter e.sites fun site name =>
    ((defining? site name).getD b.types).nominal? name
  let roles := Thunk.mk fun _ => e.sites.foldl (init := b.roles.get) fun known site =>
    match site.boundary with
    | .family _ origin rows =>
      if rows.isEmpty || known.contains origin then known else known.insert origin (Thunk.mk fun _ => b.declaredRoles origin.1 rows)
    | _ => known
  {b with sites := e.sites, localFamilyFile := e.localFamilyFile, typeName? := some {resolve with parameter,frameNames?},roles}

/-- Body names resolve at the implementation site. -/
structure ImplementationSite extends Rows.Row where
  qualifier : String
  headers : Surface.Frame.HeaderScope

/-- Bodies share their expansion and row numbers with prepared declarations.
    Physical procedures retain their lexically resolved slots and frame names. -/
structure FrameSource where
  expansion : Option Surface.Frame.Expansion := none
  headers : Bodies.Headers := {}
  procedures : Bodies.Procedures := {}
  inferred : List Nat := []
  interfaces : Bodies.Interfaces := {}
  scope : FrameInterface := {}
  privateTables : Surface.Frame.Tables := {}
  privateCases : Surface.Frame.Codes := {}
  implementations : Array ImplementationSite := #[]
  deriving Inhabited

def FrameSource.localCodes (s : FrameSource) :=
  if s.privateCases.direct.isEmpty && s.privateCases.staticTables.isEmpty then s.scope.codes
  else s.privateCases.includeDirect s.scope.codes

/-- The import index includes this file's published layouts. Only its
    private fields and peer grants can extend that view. -/
def FrameSource.localScope (s : FrameSource) (imports : FrameInterface) : FrameInterface :=
  let own := s.scope
  let calls := imports.calls.withLocals own.calls
  let visible := if imports.shapes.indirect.isSome then imports.shapes else imports.shapes.includeDirect own.shapes
  let shapes := s.interfaces.fold (fun shapes _ (_,_,ds) =>
    ds.foldl (fun layouts d =>
      let (hidden,_,words) := recordModifiers d.header.words
      if hidden || words.head? == some "resource" then layouts.declare d else layouts) shapes) visible
  {imports with calls,
                codes := imports.codes.includeDirect s.localCodes
                shapes := calls.layouts shapes own.calls
                tables := (imports.tables.insertMany own.tables).insertMany s.privateTables}

end Vive.Source
