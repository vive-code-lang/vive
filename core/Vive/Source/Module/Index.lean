-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FrameInterface
import Vive.Source.Reachable

/-! File scopes share the defining paths of public declarations.
    Resolve literal and projected rows only when a caller selects them. -/
namespace Vive.Source

abbrev Origins (α : Type) := Std.HashMap String (String × α)
abbrev CodeOrigins := Origins Surface.Frame.CodeGroup
abbrev RowOrigins := Std.HashMap String (List (String × Surface.Frame.NamedRows))

def RowOrigins.addProvider (index : RowOrigins) (file : String) (provider : FrameInterface) : RowOrigins :=
  provider.codes.staticTables.fold (fun acc name rows => acc.insert name ((file,rows)::acc.getD name [])) index

/-- A diamond reaches one authored table. Distinct visible providers
    sharing a collection name are diagnosed by the selection. -/
private def visibleRows? (providers : List (String × α)) (paths : ImportPaths)
    (resolve : α → Option Surface.Frame.NamedRows) : Option Surface.Frame.NamedRows :=
  providers.foldl (fun found (file,t) =>
    if paths.contains file then Surface.Frame.NamedRows.merge? found (resolve t) else found) none

def RowOrigins.lookup? (index : RowOrigins) (paths : ImportPaths) (name : String) :=
  visibleRows? (index.getD name []) paths some

def Origins.lookup? (origins : Origins α) (paths : ImportPaths)
    (name : String) : Option α := do
  let (origin,value) ← origins[name]?
  guard (paths.contains origin)
  return value

def CodeOrigins.addProvider (origins : CodeOrigins) (file : String) (provider : FrameInterface) : CodeOrigins :=
  provider.codes.direct.fold (fun index name group => index.insert name (file,group)) origins

/-- Gather the direct imports of one file. Resolve a code family from a
    transitive provider on demand, sharing the call resolver's lazy path set. -/
def FrameInterface.importProviders (calls : Surface.Frame.Callables) (deps : List String)
    (headers : Std.HashMap String FrameInterface) (origins : CodeOrigins) (paths : ImportPaths) :
    FrameInterface :=
  let env := deps.foldl (fun scope dep => scope.importFields (headers.getD dep {})) {calls}
  if !origins.isEmpty && !deps.isEmpty then
    let indirect := origins.lookup? paths
    {env with codes := {env.codes with indirect := some indirect}}
  else env

abbrev NominalIndex := Std.HashMap String (List String)

def NominalIndex.lookup? (index : NominalIndex) (visible : String → Bool) (name : String) :=
  if (index.getD name []).any visible then some name else none

structure DeclarationIndex where
  nominals : Thunk NominalIndex := .pure {}
  headers : Std.HashMap String FrameInterface := {}
  origins : CodeOrigins := {}
  rows : RowOrigins := {}

def DeclarationIndex.add (index : DeclarationIndex) (file : String) (provider : FrameInterface) :=
  if provider.codes.direct.isEmpty && provider.codes.staticTables.isEmpty then index
  else {index with
    headers := index.headers.insert file provider
    origins := index.origins.addProvider file provider
    rows := index.rows.addProvider file provider}

/-- The first phase indexes literal rows. Generated families are shared
    thunks ordered by imports and are forced only by a declaration that
    selects one of them. -/
abbrev Projection := String × Thunk Surface.Frame.Codes

structure Projections where
  groups : Std.TreeMap String Projection := {}
  tables : Std.TreeMap String (List Projection) := {}
  generated : List Projection := []

inductive Collection where
  | codes (name : String)
  | table (name : String)
  | generated

def Projections.insert (index : Projections) (key : Collection) (provider : Projection) :=
  match key with
  | .codes n => {index with groups := index.groups.insert n provider}
  | .table n => {index with tables := index.tables.insert n (provider :: index.tables.getD n [])}
  | .generated => {index with generated := provider :: index.generated}

def Projection.select? (paths : ImportPaths) (providers : List Projection)
    (read : Surface.Frame.Codes → Option α) :=
  providers.findSome? fun (file,rows) => if paths.contains file then read rows.get else none

def Projections.lookup? (index : Projections) (paths : ImportPaths) (name : String) :=
  Projection.select? paths (index.groups[name]?.toList ++ index.generated) (·.group? name)

def Projections.nominal? (index : Projections) (paths : ImportPaths) (name : String) :=
  Projection.select? paths index.generated (·.nominal? name)

def Projections.lookupRows? (index : Projections) (paths : ImportPaths) (name : String) :=
  visibleRows? (index.tables.getD name [] ++ index.generated) paths fun sources => sources.get.staticTables[name]?

/-- Keep each lazy scope in the closure so selections reuse it. -/
@[noinline] def DeclarationIndex.lookup? (scope : Thunk Surface.Frame.Codes) (external : Surface.Frame.Codes)
    (earlier : Thunk Projections) (paths : Thunk ImportPaths) (name : String) : Option Surface.Frame.CodeGroup :=
  scope.get.group? name <|> external.group? name <|> earlier.get.lookup? paths.get name

abbrev ProjectionScopes := Std.HashMap String Projections
abbrev DeclarationScopes := DeclarationIndex × Thunk ProjectionScopes

end Vive.Source
