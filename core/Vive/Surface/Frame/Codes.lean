-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax
import Vive.Source.Syntax
import Vive.Core.WordLiteral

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
def CodeGroup.column? (group : CodeGroup) (field : String) : Option String := do
  guard (field != "mask")
  let fields ← CodeColumns.schema? (← group.attributes).declaration
  guard (fields.any (·.startsWith (field ++ ":")))
  return group.family ++ "_" ++ field

/-- An opened family supplies its member index directly. Several families
    share one index recording both names at a conflicting spelling. -/
inductive CodeIndex where
  | none
  | single (group : CodeGroup)
  | merged (index : Std.HashMap String (Except String (Option (CodeGroup × Nat))))
  deriving Inhabited

structure CodeSymbols where
  index : CodeIndex := .none
  queries : Std.HashSet String := {}
  deriving Inhabited

def CodeSymbols.none : CodeSymbols := {}

/-- Both scalar spellings are keyed by the source member name and its
    owner. Equal integer tags in different dictionaries are independent. -/
@[inline] private def CodeSymbols.lookup? (opened : CodeSymbols) (name : String)
    (get : CodeGroup → Nat → Option α) : Except String (Option α) := do
  match opened.index with
  | .none => return Option.none
  | .single g => return g.byName[name]?.bind (get g)
  | .merged index =>
    let hit ← index.getD name (.ok Option.none)
    return hit.bind fun (g,n) => get g n

def CodeSymbols.find? (opened : CodeSymbols) (name : String) : Except String (Option Nat) :=
  opened.lookup? name fun _ n => some n

def CodeSymbols.column? (opened : CodeSymbols) (name field : String) : Except String (Option (String × Nat)) :=
  opened.lookup? name fun g n => (g.column? field).map (·,n)

structure CodeGroup.Builder where
  byName : Std.HashMap String Nat := {}
  members : Array (String × Nat) := #[]
  seen : Std.HashSet Nat := {}
  next : Nat := 0

def CodeGroup.parseMember (line : Source.Line) (token : String) (next : Nat) : Except String (String × Nat) := do
  unless token.contains '=' do return (token,next)
  let [member,raw] := token.splitOn "=" | line.problem s!"invalid code '{token}'"
  let some n ← (Core.wordLiteral? raw).mapError (line.location ++ ": " ++ ·)
    | line.problem s!"expected a word value for '{member}'"
  return (member,n.toNat)

def CodeGroup.Builder.add (family : String) (line : Source.Line) (b : Builder) (token : String) :
    Except String Builder := do
  let (member,value) ← CodeGroup.parseMember line token b.next
  unless Identifier.valid member do line.problem s!"invalid code '{member}'"
  if b.byName.contains member then line.problem s!"duplicate code '{family}::{member}'"
  if value ≥ 2^64 then line.problem s!"code '{member}' exceeds a word"
  -- Extract the set before the push so the builder can release its array reference.
  let seen := b.seen
  if seen.contains value then line.problem s!"duplicate value {value} in '{family}'"
  return {
    byName := b.byName.insert member value
    members := b.members.push (member,value)
    seen := seen.insert value
    next := value + 1
  }

def CodeGroup.Builder.row (family : String) (b : Builder) (line : Source.Line) : Except String Builder :=
  line.words.foldlM (Builder.add family line) b

def CodeGroup.read (header : Source.Line) (body : Array Source.Line) : Except String CodeGroup := do
  let b ← body.foldlM (CodeGroup.Builder.row header.words[1]!) {}
  if b.members.isEmpty then header.problem s!"empty code family '{header.words[1]!}'"
  return {family := header.words[1]!, byName := b.byName, members := b.members}

/-- Export resolved values so clients need no numbering rules. -/
def CodeGroup.header (group : CodeGroup) (d : Source.Declaration) : Source.Declaration :=
  if !(d.body.any fun row => row.words.any (·.contains '=')) then d else Id.run do
    let mut i := 0
    let mut body := #[]
    for row in d.body do
      let stop := i + row.words.length
      let members := (group.members.extract i stop).toList.map fun (name,n) => s!"{name}={n}"
      body := body.push {row with content := .text members}
      i := stop
    return {d with body}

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
  observe? : Option (String → Std.HashSet String → Std.HashSet String) := none
  deriving Inhabited

def Codes.observe (codes : Codes) (name : String) (seen : Std.HashSet String) :=
  match codes.observe? with | some f => f name seen | none => seen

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

def Codes.inOwner (codes : Codes) (names : Std.HashMap String String) :=
  if names.isEmpty then codes else
  {codes with direct := {}, indirect := some fun n => codes.group? (names.getD n n)}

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

/-- Split before capitals at word boundaries, including the end of an acronym. -/
def Codes.macroName (name : String) : String := Id.run do
  let chars := name.toList.toArray
  let mut symbol := "VIVE_CODES_"
  let mut prev := '_'
  for h : i in [:chars.size] do
    let c := chars[i]
    if c.isUpper && (prev.isLower || prev.isDigit || (prev.isUpper && chars[i+1]?.any Char.isLower)) then
      symbol := symbol.push '_'
    symbol := symbol.push c.toUpper
    prev := c
  return symbol

/-- Supply the conventional symbol before ordinary header checks and lookup expansion. -/
def Codes.namedMacro (words : List String) : List String :=
  match words with
  | "codes" :: name :: "c" :: suffix =>
    if suffix.isEmpty || suffix.head? == some "lookup" then
      "codes" :: name :: "c" :: Codes.macroName name :: suffix
    else words
  | _ => words

def Codes.checkHeader (line : Source.Line) (name : String) (options : List String) : Except String Unit := do
  unless Identifier.valid name do line.problem "expected a code family name"
  match options with
  | [] => pure ()
  | ["c",symbol] =>
    unless symbol.startsWith "VIVE_CODES_" && symbol.length > 11 &&
        Identifier.valid symbol && (symbol.splitOn "__").length == 1 do
      line.problem "expected a C macro name starting with VIVE_CODES_"
  | _ => line.problem "expected codes NAME [c VIVE_CODES_NAME]"

/-- Keep member order and any column data together through imports.
    A qualified member reference still resolves to its ordinal. -/
def Codes.declare (codes : Codes) (d : Source.Declaration) (attrs : Option CodeGroup.Attributes := none) :
    Except String (Codes × CodeGroup) := do
  let "codes" :: name :: options := d.header.words | d.header.problem "expected a code family name"
  Codes.checkHeader d.header name options
  let group ← CodeGroup.read d.header d.body
  let group := match attrs with | none => group | some a => {group with attributes := some a}
  return ({codes with direct := codes.direct.insert name group},group)

def Codes.add (codes : Codes) (d : Source.Declaration) : Except String Codes := do
  if d.header.words.head? == some "codes" then return (← codes.declare d).1
  return codes.includeTable d

def Codes.qualified? (name : String) : Option (String × String) := do
  guard (name.contains ':')
  let [group,member] := name.splitOn "::" | none
  guard (Identifier.valid group && (Identifier.valid member || member == "*"))
  return (group,member)

inductive CodeRead where
  | ordinal
  | mask
  | column (table : String)
  deriving DecidableEq

def CodeRead.suffix? (codes : Codes) (family field : String) : Option CodeRead :=
  if field == "mask" then some .mask
  else (codes.group? family).bind fun g => (g.column? field).map .column

structure CodeLabel where
  family : String
  member : String
  extra : Nat
  read : CodeRead

/-- A family argument may arrive as a single qualified token. -/
def CodeLabel.joined? (name : String) (codes : Codes := {}) : Option CodeLabel := do
  guard (name.contains ':')
  if let [code,field] := name.splitOn "." then
    let (family,member) ← Codes.qualified? code
    guard (Identifier.valid member)
    return ⟨family,member,0,← CodeRead.suffix? codes family field⟩
  let (family,member) ← Codes.qualified? name
  return ⟨family,member,0,.ordinal⟩

/-- Count the tokens after the first that belong to this code reference. -/
def Codes.codeAt? (name : String) (tokens : Array Token) (i : Nat) (codes : Codes := {}) : Option CodeLabel := do
  let ref ← CodeLabel.joined? name codes <|> do
    guard (tokens[i+1]?.any (·.text == ":") && tokens[i+2]?.any (·.text == ":"))
    return ⟨name,(← tokens[i+3]?).text,3,.ordinal⟩
  let j := i+1+ref.extra
  if tokens[j]?.any (·.text == ".") && !tokens[j+2]?.any (·.text == "(")
      && ref.read == .ordinal && Identifier.valid ref.member then
    if let some term := tokens[j+1]?.bind (fun t => CodeRead.suffix? codes ref.family t.text) then
      return {ref with read := term, extra := ref.extra + 2}
  return ref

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

/-- Unique consecutive values need only one range. Otherwise retain source order. -/
def CodeGroup.membership (group : CodeGroup) (site : Site) : Array Token := Id.run do
  let values := group.members.map Prod.snd
  let lo := values.foldl min values[0]!
  let hi := values.foldl max lo + 1
  if hi - lo == values.size && hi < 2^64 then
    return #[site.token (toString lo),site.token "..",site.token (toString hi)]
  let entries := List.intersperse "," (values.toList.map toString)
  return (("[" :: entries ++ ["]"]).map site.token).toArray

/-- A word-valued static expression needs the cell itself. Other
    expressions index the column's table after resolving the same name. -/
abbrev ColumnReader := CodeGroup → String → Nat → Except String String

def Codes.expand (codes : Codes) (path : String) (result : Array Token) (token : Token)
    (name member : String) (read := CodeRead.ordinal) (readCell : Option ColumnReader := none) : Except String (Array Token) := do
  let some group := codes.group? name
    | failAt path token.toSite "S_SYNTAX" (if member == "[" then s!"unknown code family '{name}'"
        else s!"unknown code '{name}::{member}'")
  if member == "[" && result.back?.any (·.text == "in") then
    return result.push {token with text := "["}
  if member == "*" then
    unless result.back?.any (·.text == "in") do
      failAt path token.toSite "S_SYNTAX" "use a whole code family after 'in'"
    return result ++ group.membership token.toSite
  match group.value name member (read == .mask) with
  | .error msg => failAt path token.toSite "S_SYNTAX" msg
  | .ok value =>
    let ordinal := {token with text := toString value}
    match read with
    | .column table =>
      match readCell with
      | none =>
        let name := token.toSite.token
        return result ++ #[name table,name "[",ordinal,name "]"]
      | some atRow =>
        match atRow group table value with
        | .ok digits => return result.push {token with text := digits}
        | .error msg => failAt path token.toSite "S_SYNTAX" msg
    | _ => return result.push ordinal

def Codes.resolveWith (codes : Codes) (path : String) (tokens : Array Token)
    (readCell : Option ColumnReader) : Except String (Array Token) :=
  go 0 none #[]
where
  go (i : Nat) (subset : Option String) (result : Array Token) : Except String (Array Token) := do
    if h : i < tokens.size then
      let token := tokens[i]
      -- Within a subset, qualify bare names and leave list punctuation
      -- to the ordinary membership parser.
      let label := match subset with
        | none => Codes.codeAt? token.text tokens i codes
        | some family =>
          if token.text == "," || token.text == "]" then none else some ⟨family,token.text,0,.ordinal⟩
      if let some ⟨name,member,extra,read⟩ := label then
        go (i+1+extra) (if member == "[" then some name else subset)
          (← codes.expand path result token name member read readCell)
      else go (i+1) (if token.text == "]" then none else subset) (result.push token)
    else return result
  termination_by tokens.size - i

def Codes.resolve (codes : Codes) (path : String) (tokens : Array Token) :=
  codes.resolveWith path tokens none

end Vive.Surface.Frame
