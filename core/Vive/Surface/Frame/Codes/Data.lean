-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Surface.Frame.Origins
import Vive.Surface.Frame.TypeAnnotation
import Vive.Source.Headers.Products
import Vive.Surface.Token
import Vive.Source.Exports.Data
import Vive.Surface.Frame.CodeNames.Pool
import Vive.Surface.Frame.CodeColumns.Pool

/-! Code families, their imported rows and scoped member lookup. -/
namespace Vive.Surface.Frame

/-- Right-to-left insertion keeps the first spelling in declaration order. -/
def CodeGroup.namesByValue (entries : Array (String × Nat)) : Std.HashMap Nat String :=
  entries.foldr (fun row names => names.insert row.2 row.1) {}

/-- A closed interval includes the largest word. Sparse lists retain
    declaration order. The token spellings are shared across use sites. -/
def CodeGroup.testWords (members : Array (String × Nat)) : List String :=
  let lo := members.foldl (fun n m => min n m.2) members[0]!.2
  let hi := members.foldl (fun n m => max n m.2) lo
  if hi + 1 - lo == members.size then [toString lo,"..=",toString hi]
  else "[" :: List.intersperse "," (members.toList.map fun m => toString m.2) ++ ["]"]

/-- Qualify only the schema. Resolve data cells in the selected row and
    the provider's scope when a consumer reads them. -/
def CodeGroup.columnIndex (attrs : Option CodeGroup.Attributes) :
    Except String (Array CodeColumns.Column) := do
  let some a := attrs | return #[]
  let d := a.declaration
  let head ← a.prepare {d with body := d.body.extract 0 1}
  CodeColumns.columns head id

def CodeGroup.columnKinds (attrs : Option CodeGroup.Attributes)
    (fields : Except String (Array CodeColumns.Column)) : Except String Tables := do
  let some a := attrs | return {}
  let columns ← fields
  return Analysis.Indexed.foldlArrayM (m := Id) columns {} (choose a)
where
  choose (a : CodeGroup.Attributes) (kinds : Tables) (j : Nat) (col : CodeColumns.Column) :=
    kinds.insert col.field (col.numericKind?.getD (.bytes (ByteColumn.read a col j)))

/-- The declaration owns the schema and the shared pools for its byte columns. -/
structure CodeGroup.Schema (attrs : Option CodeGroup.Attributes) where
  val : Except String (Array CodeColumns.Column)
  property : val = CodeGroup.columnIndex attrs
  kinds : Thunk {ks // ks = CodeGroup.columnKinds attrs val} :=
    Thunk.mk fun _ => ⟨CodeGroup.columnKinds attrs val,rfl⟩

def CodeGroup.schema (attrs : Option CodeGroup.Attributes) : Thunk (CodeGroup.Schema attrs) :=
  Thunk.mk fun _ => {val := columnIndex attrs,property := rfl}

structure CodeGroup where
  family : String
  site : Source.Line := default
  byName : Std.HashMap String Nat
  members : Array (String × Nat)
  attributes : Option CodeGroup.Attributes := none
  byValue : Thunk {m // m = CodeGroup.namesByValue members} :=
    Thunk.mk fun _ => ⟨CodeGroup.namesByValue members,rfl⟩
  test : Thunk {words // words = (CodeGroup.testWords members).toArray} :=
    Thunk.mk fun _ => ⟨(CodeGroup.testWords members).toArray,rfl⟩
  columns : Thunk (CodeGroup.Schema attributes) := CodeGroup.schema attributes
  namePool : Thunk {p // p = NameIndex.pack members} :=
    Thunk.mk fun _ => ⟨NameIndex.pack members,rfl⟩

def CodeGroup.withAttributes (group : CodeGroup) (attrs : CodeGroup.Attributes) : CodeGroup :=
  {group with attributes := some attrs, columns := schema (some attrs)}

/-- Indexed reads of one family share their keys, offsets and name bytes. -/
def CodeGroup.spellings (g : CodeGroup) : NameIndex × BytePool := g.namePool.get.val

instance : Inhabited CodeGroup := ⟨{family := "", byName := {}, members := #[]}⟩

/-- Match a declared field on its owning family. Numeric and byte
    columns both have canonical table names, also in imported headers. -/
def CodeGroup.column? (group : CodeGroup) (field : String) : Option ColumnName := do
  let types ← group.columns.get.kinds.get.val.toOption
  guard (types.contains field)
  return ⟨group.family,field⟩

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
  rendered : Std.TreeMap String (Thunk (Option CodeGroup × Option NamedRows)) := {}
  issued : Thunk Source.Issued := .pure {}
  /-- The caller supplies operands with no foreign module site. -/
  caller? : Option String := none
  owner? : Site → Option ModuleSite := fun _ => none
  products : Thunk Source.Headers.ProductIndex := .pure {}
  enclosingProducts? : Option (Thunk Source.Headers.ProductIndex) := none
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

instance : Inhabited Codes := ⟨{}⟩

def Codes.unknownFamily (name : String) (member? : Option String := none) :=
  match member? with
  | some member => s!"unknown code '{name}::{member}'"
  | none => s!"unknown code family '{name}'"

/-- Remap expanded source rows only when a consumer binds their columns. -/
def Codes.mapOrigins (codes : Codes) (locate : Source.Declaration → Source.Declaration) : Codes :=
  let staticTables := codes.staticTables.map fun _ rows =>
    match rows with
    | .table t => NamedRows.table {t with site := (locate {header := t.site}).header}
    | .invalid e => .invalid e
  {codes with staticTables, direct := codes.direct.map fun _ group =>
    let group := {group with site := (locate {header := group.site}).header}
    match group.attributes with
    | some (.source d names pending) => group.withAttributes (.source (d.map locate) names pending)
    | _ => group}

def Codes.group? (codes : Codes) (name : String) : Option CodeGroup :=
  codes.direct[name]? <|> match codes.rendered[name]? with
    | none => codes.indirect.bind (· name)
    | some d => d.get.1

def NamedRows.merge? (a b : Option NamedRows) : Option NamedRows :=
  match a,b with
  | some x,some y => some (x.merge y)
  | _,_ => a <|> b

def Codes.namedRows? (s : Codes) (name : String) : Option NamedRows :=
  let earlier := match s.rendered[name]? with
    | none => s.inheritedRows? name
    | some d => d.get.2
  NamedRows.merge? (s.staticTables[name]?) earlier

def Codes.sibling (codes : Codes) (site : Option ModuleSite) (kind : Source.Issued → Source.Issuers)
    (name : String) (before? : Option Nat := none) :=
  site.any fun owner =>
    owner.instance?.isSome && (kind codes.issued.get).owns owner name before?

/-- A literal belongs to its provider unless this invocation has
    already emitted the declaration it selects. -/
@[inline] def Codes.inDefinition (codes : Codes) (scope : Source.FileExports)
    (owner : Option ModuleSite := none) (before? : Option Nat := none) : Codes :=
  let {provider?,providerRows?,..} := codes
  let select := fun n => if codes.sibling owner (·.codes) n before? then codes.group? n else scope.codes[n]?.bind provider?
  let rows := fun n => if codes.sibling owner (·.tables) n before? then codes.namedRows? n else scope.tables[n]?.bind providerRows?
  {codes with direct := {},staticTables := {},rendered := {},indirect := some select,inheritedRows? := rows}

def Codes.atSite (codes : Codes) (site : Site) (before? : Option Nat := none) :=
  match codes.definition? site with
  | none => codes
  | some exports => codes.inDefinition exports (codes.owner? site) before?

/-- A column keeps the provider of its label or byte splice. Arguments
    and earlier outputs read from the instantiating file. -/
def Codes.labelReader (codes : Codes) (site : Option ModuleSite) (before? : Option Nat) : String → Option Codes :=
  match site.bind (fun owner => codes.declaration? owner.file) with
  | none => fun _ => none
  | some ns =>
    let provider := codes.inDefinition ns
    fun name => if codes.sibling site (·.codes) name before? then none else some provider

def Codes.groupAt? (codes : Codes) (t : Token) :=
  (codes.atSite t.toSite).group? t.text

def Codes.inOwner (codes : Codes) (names : Std.HashMap String String) :=
  if names.isEmpty then codes else
  {codes with direct := {}, rendered := {}, indirect := some fun n =>
    names[n]?.bind fun id => codes.provider? id <|> codes.group? id}

/-- Project a source column using the defining file's family names. An
    archived column has already bound each cell to its stored value. -/
def CodeGroup.Attributes.scope (attrs : CodeGroup.Attributes) (codes : Codes) : Codes :=
  match attrs with
  | .compiled _ => codes
  | .source _ names _ => codes.inOwner names

def Codes.columnScope (codes : Codes) (d : Source.Declaration) :=
  match (codes.group? d.header.words[1]!).bind (·.attributes) with
  | some a => a.scope codes
  | none => codes

@[inline] private def addRows (tables : Std.HashMap String NamedRows) (name : String) (v : NamedRows) :=
  tables.insert name ((tables[name]?).elim v (·.merge v))

-- Destructure before updating so the lookup functions do not capture the previous maps.
def Codes.includeTable (codes : Codes) (d : Source.Declaration) : Codes :=
  let {staticTables,..} := codes
  {codes with staticTables := match d.header.words with
    | ["static","table",name] => addRows staticTables name (NamedRows.ofDeclaration d)
    | _ => staticTables}

def Codes.includeDirect (scope provider : Codes) : Codes :=
  let {staticTables,direct,..} := scope
  let tables := if provider.staticTables.isEmpty then staticTables else provider.staticTables.fold addRows staticTables
  {scope with staticTables := tables, direct := direct.insertMany provider.direct}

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
