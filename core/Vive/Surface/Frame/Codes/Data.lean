-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Origins
import Vive.Surface.Token
import Vive.Source.Exports.Data
import Vive.Surface.Frame.CodeNames.Pool
import Vive.Source.Syntax

/-! Code families, their imported rows and scoped member lookup. -/
namespace Vive.Surface.Frame

inductive CodeGroup.Attributes where
  | source (rows : Thunk Source.Declaration) (names : Std.HashMap String String)
  | compiled (rows : Source.Declaration)

def CodeGroup.Attributes.declaration : CodeGroup.Attributes → Source.Declaration
  | .source d _ => d.get
  | .compiled d => d

/-- Right-to-left insertion keeps the first spelling in declaration order. -/
def CodeGroup.namesByValue (entries : Array (String × Nat)) : Std.HashMap Nat String :=
  entries.foldr (fun row names => names.insert row.2 row.1) {}

structure CodeGroup where
  family : String
  byName : Std.HashMap String Nat
  members : Array (String × Nat)
  attributes : Option CodeGroup.Attributes := none
  byValue : Thunk {m // m = CodeGroup.namesByValue members} :=
    Thunk.mk fun _ => ⟨CodeGroup.namesByValue members,rfl⟩
  namePool : Thunk {p // p = NameIndex.pack members} :=
    Thunk.mk fun _ => ⟨NameIndex.pack members,rfl⟩

/-- Indexed reads of one family share their keys, offsets and name bytes. -/
def CodeGroup.spellings (g : CodeGroup) : NameIndex × BytePool := g.namePool.get.val

instance : Inhabited CodeGroup := ⟨{family := "", byName := {}, members := #[]}⟩

structure CodeSelection where
  family : Token
  opened : Bool := false
  deriving Inhabited

/-- A family with attributes has one name per row. Collect names before
    resolving attribute values so references follow normal import visibility. -/
def CodeColumns.schema? (d : Source.Declaration) : Option (List String) := do
  guard (d.header.words.head? == some "codes")
  let "columns" :: fields := (← d.body[0]?).words | none
  guard (fields.any (·.contains ':'))
  return fields

/-- Match a declared field on its owning family. Numeric and byte
    columns both have canonical table names, also in imported headers. -/
def CodeGroup.column? (group : CodeGroup) (field : String) : Option ColumnName := do
  guard (field != "mask")
  let fields ← CodeColumns.schema? (← group.attributes).declaration
  guard (fields.any (·.startsWith (field ++ ":")))
  return ⟨group.family,field⟩

/-- An opened family supplies its member index directly. Several families
    share one index recording both names at a conflicting spelling. -/
inductive CodeSymbols where
  | none
  | single (group : CodeGroup)
  | merged (index : Std.HashMap String (Except String (Option (CodeGroup × Nat))))
  deriving Inhabited

/-- Both scalar spellings are keyed by the source member name and its
    owner. Equal integer tags in different dictionaries are independent. -/
@[inline] private def CodeSymbols.lookup? (opened : CodeSymbols) (name : String)
    (get : CodeGroup → Nat → Option α) : Except String (Option α) := do
  match opened with
  | .none => return Option.none
  | .single g => return g.byName[name]?.bind (get g)
  | .merged index =>
    let hit ← index.getD name (.ok Option.none)
    return hit.bind fun (g,n) => get g n

def CodeSymbols.find? (opened : CodeSymbols) (name : String) : Except String (Option Nat) :=
  opened.lookup? name fun _ n => some n

def CodeSymbols.column? (opened : CodeSymbols) (name field : String) : Except String (Option (ColumnName × Nat)) :=
  opened.lookup? name fun g n => (g.column? field).map (·,n)

/-- A literal row source retains the spelling of every cell until a
    selection binds it. Two visible definitions cannot select a single provider. -/
structure LiteralRows where
  site : Source.Line
  width : Nat
  rows : Array (Array String)
  valid : rows.all fun row => row.size == width && row.all (!·.contains '\n')

inductive NamedRows where
  | table (contents : LiteralRows)
  | invalid (issue : String)

/-- The same constructor covers parsed source and archived metadata. -/
def NamedRows.ofDeclaration (d : Source.Declaration) : NamedRows :=
  let rows := d.body.map (·.words.toArray)
  let width := rows[0]!.size
  if h : rows.all (fun row => row.size == width && row.all (!·.contains '\n')) then
    .table ⟨d.header,width,rows,h⟩
  else .invalid s!"invalid literal rows in static table '{d.header.words[2]!}'"

def NamedRows.merge (a b : NamedRows) : NamedRows :=
  match a,b with
  | .table x,.table y =>
    if x.site.file == y.site.file && x.site.number == y.site.number then b
    else .invalid s!"ambiguous collection '{x.site.words[2]!}'"
  | .invalid _,_ => a
  | _,.invalid _ => b

structure Codes where
  staticTables : Std.HashMap String NamedRows := {}
  inheritedRows? : String → Option NamedRows := fun _ => none
  direct : Std.HashMap String CodeGroup := {}
  indirect : Option (String → Option CodeGroup) := none
  /-- A public column may refer to private labels in its defining module. -/
  provider? : String → Option CodeGroup := fun _ => none
  providerRows? : String → Option NamedRows := fun _ => none
  fragmentSites : Array RowOrigin := #[]
  declaration? : String → Option Source.FileExports := fun _ => none
  definition? : Site → Option Source.FileExports := fun _ => none
  deriving Inhabited

def Codes.unknownFamily (name : String) (member? : Option String := none) :=
  match member? with
  | some member => s!"unknown code '{name}::{member}'"
  | none => s!"unknown code family '{name}'"

def Codes.familyName (name : String) :=
  if name.contains '.' then (name.splitOn ".").all (Identifier.valid ·)
  else Identifier.valid name

def Codes.parts? (name : String) : Option (String × String) := do
  guard (name.contains ':')
  let [group,member] := name.splitOn "::" | none
  guard (Codes.familyName group)
  return (group,member)

def Codes.qualified? (name : String) :=
  (Codes.parts? name).filter fun (_,key) => Identifier.valid key || key == "*"

/-- Remap expanded source rows only when a consumer binds their columns. -/
def Codes.mapOrigins (codes : Codes) (locate : Source.Declaration → Source.Declaration) : Codes :=
  let staticTables := codes.staticTables.map fun _ rows =>
    match rows with
    | .table t => NamedRows.table {t with site := (locate {header := t.site}).header}
    | .invalid e => .invalid e
  {codes with staticTables, direct := codes.direct.map fun _ group =>
    match group.attributes with
    | some (.source d names) => {group with attributes := some (.source (d.map locate) names)}
    | _ => group}

def Codes.group? (codes : Codes) (name : String) : Option CodeGroup :=
  codes.direct[name]? <|> codes.indirect.bind (· name)

/-- Restrict lookup to the selections of a template's defining file.
    A missing selection cannot fall through to a client's declarations. -/
def Codes.inDefinition (codes : Codes) (scope : Source.FileExports) : Codes :=
  {codes with direct := {}, staticTables := {},
              indirect := some fun n => scope.codes[n]?.bind codes.provider?,
              inheritedRows? := fun n => scope.tables[n]?.bind codes.providerRows?}

def Codes.atSite (codes : Codes) (site : Site) :=
  (codes.definition? site).elim codes codes.inDefinition

def Codes.groupAt? (codes : Codes) (t : Token) :=
  (codes.atSite t.toSite).group? t.text

def Codes.inOwner (codes : Codes) (names : Std.HashMap String String) :=
  if names.isEmpty then codes else
  {codes with direct := {}, indirect := some fun n =>
    let id := names.getD n n
    codes.provider? id <|> codes.group? id}

/-- Project a source column using the defining file's family names. An
    archived column has already bound each cell to its stored value. -/
def CodeGroup.Attributes.scope (attrs : CodeGroup.Attributes) (codes : Codes) : Codes :=
  match attrs with
  | .compiled _ => codes
  | .source _ names => codes.inOwner names

def Codes.columnScope (codes : Codes) (d : Source.Declaration) :=
  match (codes.group? d.header.words[1]!).bind (·.attributes) with
  | some a => a.scope codes
  | none => codes

/-- Storage directives count family members in declaration order. Sparse
    numeric assignments do not enlarge the ordinal domain. -/
def Codes.extent (codes : Codes) (operand : String) : String :=
  if operand.endsWith ".len" then
    (codes.group? (operand.dropRight 4)).elim operand (fun g => toString g.members.size)
  else operand

def NamedRows.merge? (a b : Option NamedRows) : Option NamedRows :=
  match a,b with
  | some x,some y => some (x.merge y)
  | _,_ => a <|> b

def Codes.namedRows? (s : Codes) (name : String) : Option NamedRows :=
  NamedRows.merge? (s.staticTables[name]?) (s.inheritedRows? name)

def Codes.includeTable (codes : Codes) (d : Source.Declaration) : Codes :=
  let staticTables := match d.header.words with
    | ["static","table",name] =>
      let v := NamedRows.ofDeclaration d
      codes.staticTables.insert name ((codes.staticTables[name]?).elim v (·.merge v))
    | _ => codes.staticTables
  {codes with staticTables}

def Codes.includeTables (scope provider : Codes) : Codes :=
  let tables := if provider.staticTables.isEmpty then scope.staticTables else
    provider.staticTables.fold (fun m k v => m.insert k ((m[k]?).elim v (·.merge v))) scope.staticTables
  {scope with staticTables := tables}

def Codes.includeDirect (scope provider : Codes) : Codes :=
  {scope.includeTables provider with direct := scope.direct.insertMany provider.direct.toList}

def CodeGroup.bit (family member : String) (n : Nat) : Except String Nat :=
  if n < 64 then .ok (1 <<< n)
  else .error s!"code '{family}::{member}' does not fit a word mask"

def CodeGroup.spelling? (g : CodeGroup) (tag : String) : Option String := do
  let n ← tag.toNat?
  let direct := g.members[n]?.filter (·.2 == n)
  direct.map Prod.fst <|> g.byValue.get.val[n]?

def CodeGroup.value (group : CodeGroup) (family member : String) (mask := false) : Except String Nat := do
  let some n := group.byName[member]? | throw s!"unknown code '{family}::{member}'"
  if mask then CodeGroup.bit family member n else return n

end Vive.Surface.Frame
