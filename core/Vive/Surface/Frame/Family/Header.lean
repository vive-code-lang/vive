-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Tables
import Vive.Analysis.Membership
import Vive.Surface.Frame.CodeColumns.Cells
import Vive.Surface.Frame.Family.Range
import Vive.Surface.Frame.Logical.Rows
import Vive.Surface.Frame.Origins

/-! A static loop binds names or tuples from literals and visible declarations. -/
namespace Vive.Surface.Frame
open scoped Pass.Recursion

abbrev RowSites := Option (String → Option CellSite)

@[inline] def RowSites.get? (sites : RowSites) (key : String) := sites.bind (· key)

/-- The column index covers every literal binder except an optional leading ordinal. -/
def FamilySites.Covers (names : Array String) (columns : Std.HashMap String Nat) :=
  ∀ key, names.contains key = (columns[key]?.isSome || names[0]? == some key)

inductive FamilySites (names : Array String) where
  | common (selector? : Option CellSite) (index : Option String)
  | cells (columns : Std.HashMap String Nat) (rows : Array (Array (String × CellSite)))
      (covers : FamilySites.Covers names columns)

structure Family where
  names : Array String
  rows : Array (Array String)
  sites : FamilySites names := .common none none
  /-- Sites refer to this bound list when a whole argument supplied the rows. -/
  argument? : Option String := none
  /-- The selector can supply names in addition to row data. -/
  catalogSupplied : Bool := false

/-- The original row indexes field names before nested binders shadow them. -/
def Family.origins (f : Family) (i : Nat) (bound : Std.HashMap String String := {}) : RowSites :=
  match f.sites with
  | .common site index => site.map fun _ key =>
      if index != some key && (bound.contains key || f.names.contains key) then site else none
  | .cells columns rows _ => rows[i]?.map fun row key => columns[key]?.bind fun j => row[j]?.map Prod.snd

-- A short body reads the array directly. A wide body can reuse a column index.
private abbrev namedColumns (names : Array String) (_width : Nat) (read : (String → Bool) → RowSites) :=
  read names.contains

@[inline] private def selectedColumns (names : Array String) (width : Nat) (read : (String → Bool) → RowSites) :=
  if width ≤ 32 then read names.contains else Analysis.withMembers names.size names.toList read

@[csimp] private theorem namedColumns_eq : namedColumns = selectedColumns := by
  funext names width read
  unfold selectedColumns
  split
  · rfl
  · apply congrArg read
    funext key
    simp

/-- Each inner column owns its cell, even when it has no source site. -/
def Family.nestedSites (f : Family) (i : Nat) (outer : RowSites) (width : Nat) : RowSites :=
  if outer.isNone then f.origins i else
  match f.sites with
  | .common site index =>
    -- A fresh constant has no cell and hides no cell from an outer row.
    if site.isNone && f.names.all (fun k => (outer.get? k).isNone) then outer
    else namedColumns f.names width fun selected => some fun key =>
      if selected key then (if index != some key then site else none) else outer.get? key
  | .cells columns rows _ =>
    let row := rows[i]?
    some fun key =>
      if let some j := columns[key]? then row.bind fun cells => cells[j]?.map Prod.snd
      else if f.names[0]? == some key then none else outer.get? key

namespace Family

/-- Static loops see declarations through the lexical bindings of the
    selector. A logical body also binds its procedure parameters. -/
structure Scope where
  codes : Codes := {}
  record? : String → Option RecordShape := fun _ => none
  site : Site := default
  bindings? : Option Substitution.Bindings := none
  sites : Array RowOrigin := #[]
  typeAt? : StaticWord.TypeAt := fun _ name _ => some name
  wrapping : Bool := false
  workerRoles : Array Token → List (String × String) := fun _ => []
  aliases : Option AliasScope := none

def Scope.tracksSites (s : Scope) := s.bindings?.isSome || !s.sites.isEmpty

/-- Declaration generation runs before admission. Only field identifiers
    may become tokens in newly generated source. -/
def declaredFields? (codes : Codes) (site : Site) (name : String) : Option (List (String × String)) := do
  let provider := (codes.definition? site).filter fun _ => !codes.sibling (codes.owner? site) (·.nominal) name
  let source := if provider.isSome then codes.enclosingProducts?.getD codes.products else codes.products
  let key := provider.elim (source.get.name? name) (·.nominals[name]?)
  let fields := key.bind source.get.shapes.product?
  fields.filter (·.all fun field => Identifier.valid field.1 true)

def Scope.fields? (s : Scope) (name : String) : Option (List (String × String)) :=
  if s.bindings?.isSome then declaredFields? s.codes s.site name
  else do return (← (← s.record? name).product).ordered

def Scope.collection (s : Scope) (name : String) :=
  s.bindings?.elim name (·.getD name name)

def Scope.privateRoots (s : Scope) (line : Nat) :=
  s.sites[line-1]?.map RowOrigin.privateRoots |>.getD (.pure {})

def fieldRows (fields : List (String × String)) (indexed : Bool) : Array (Array String) :=
  fields.toArray.mapIdx fun i (name,_) =>
    let field := Source.spellLabel name
    if indexed then #[field,toString i] else #[field]

def Scope.resolveRows (s : Scope) (name : String) (tuple : Bool) (arity : Nat) (product := false) :
    Except String (Array (Array String)) :=
  if product then
    match s.fields? name with
    | none => .error s!"unknown record '{name}'"
    | some fields =>
      if tuple && arity != 2 then .error "expected a field name or (field, index)"
      else .ok (fieldRows fields tuple)
  else match s.codes.namedRows? name with
  | none =>
    match s.codes.group? name with
    | none =>
      if (s.fields? name).isSome then .error s!"select record fields with '{name}(..)'"
      else .error s!"unknown table or code family '{name}'"
    | some group =>
      if tuple then CodeColumns.bindings s.codes group arity
      else .ok (group.members.map fun (member,_) => #[Source.spellLabel member])
  | some (.invalid error) => .error error
  | some (.table t) =>
    if (s.codes.group? name).isSome then .error s!"ambiguous collection '{name}'"
    else if t.width != arity then .error s!"static table '{name}' has {t.width} columns, found {arity} binders"
    else .ok t.rows

/-- Only a comma immediately after the first binder introduces a position.
    Parenthesized tuples bind the fields of the row itself. -/
def index? (tuple joined : Bool) : Parse (Option String) := do
  let next ← peekAt 1
  if tuple || next.text != "," then return none
  let name ← parameter joined
  expect ","
  return some name

structure Binders where
  tuple : Bool
  index? : Option String
  fields : Array String

def Binders.names (b : Binders) := b.index?.elim b.fields fun i => #[i] ++ b.fields

def Binders.family (b : Binders) (rows : Array (Array String)) : Family :=
  {names := b.names, rows := if b.index?.isSome then rows.mapIdx (fun i fields => #[toString i] ++ fields) else rows}

private theorem Binders.covers (b : Binders) : FamilySites.Covers b.names (Analysis.Indexed.positions b.fields.toList id) := by
  intro key
  rw [← Std.HashMap.contains_eq_isSome_getElem?, Analysis.Indexed.positions_eq,
      Std.HashMap.contains_ofList, List.zipIdx_map_fst]
  cases o : b.index? <;> simp [Binders.names,o]
  · exact Array.mem_of_getElem?
  · rename_i tag
    by_cases eq : tag = key <;> simp [Array.getElem?_append,eq,eq_comm (a:=key)]

/-- Literal fields share one position index. The ordinal has no cell. -/
def Binders.located (b : Binders) (rows : Array (Array (String × CellSite))) : Family :=
  {b.family (rows.map (·.map Prod.fst)) with
    sites := .cells (Analysis.Indexed.positions b.fields.toList id) rows b.covers}

def binders (joined : Bool) : Parse Binders := do
  let tuple ← accept "("
  let index ← index? tuple joined
  let fields ← parameters tuple joined index
  return ⟨tuple,index,fields⟩

/-- A tuple can continue across lines. A quoted column named `in`
    keeps its quotes in the token stream. -/
def loopSeparator? (ts : Array Token) (pos : Nat) : Option Nat := Id.run do
  let tuple := ts[pos]!.text == "("
  for i in [pos+1:ts.size] do
    if !tuple && Logical.Rows.breakBefore ts i then break
    if ts[i]!.text == "in" then return some i
  return none

def namedSource (name : String) :=
  Identifier.valid name true || name.front == '`' || pathCell name true

def Scope.atSite (s : Scope) (site : Site) :=
  {s with codes := s.codes.atSite site, site, record? := fun n => (s.typeAt? site n .fields).bind s.record?}

def Scope.constants (s : Scope) : StaticWord.Scope :=
  {codes := .pure (.ok s.codes), shapes := {indirect := some s.record?, aliasScope := s.aliases},
   lexical? := some s.typeAt?, wrapping := s.wrapping, aliases := s.aliases}

/-- A caller may supply the whole field selector as one syntax argument. -/
def openedName? (value : String) : Option String := do
  guard (value.back == ')')
  let ts ← (lex "" value 1).toOption
  let (name,c) ← (Pass.finish reference {path := "",tokens := ts}).toOption
  let (product,stop) ← (Pass.finish opened c).toOption
  guard (product && stop.tokenAt.text == "<eof>")
  return name.text

/-- Direct names and field openings have passed the lexer. An input can
    still carry an expression, including subtraction, as one string. -/
def Scope.boundRows (s : Scope) (name : String) (tuple : Bool) (arity : Nat) (product := false) :=
  let input := s.bindings?.bind (·[name]?)
  let value := input.getD name
  let opening := if product then none else openedName? value
  if input.isSome && opening.isNone && value.contains '-' && !Source.validMemberPath value then
    .error s!"Quote each hyphenated name in '{value}' with backticks."
  else s.resolveRows (Source.labelPath (opening.getD value)) tuple arity (product || opening.isSome)

/-- An enclosing loop can supply a complete path or opening as one cell. -/
@[inline] def rowPath (first : Token) : Parse Token :=
  if pathCell first.text true then take else reference

def table (scope : Option Scope) (tuple : Bool) (arity : Nat) : Parse (Array (Array String)) := do
  if let some s := scope then
    let first ← peek
    unless first.text == "[" do
      let group ← rowPath first
      let product ← opened
      match (s.atSite group.toSite).boundRows group.text (tuple || arity > 1) arity product with
      | .ok rows => return rows
      | .error msg => syntaxError group msg
  literal arity

def rangeRows (lo hi : Nat) :=
  Array.ofFn fun (i : Fin (hi-lo)) => #[toString (lo+i.val)]

def numericBound (scope : Option Scope) (part : String) : Parse Nat := do
  let value ← take
  let text := (scope.map fun s => if Identifier.valid value.text then s.collection value.text else value.text).getD value.text
  let bound := {value with text}
  unless text.front.isDigit do syntaxError bound s!"expected a literal static range {part}"
  number bound

@[inline] def boundExtra? (scope : Option Scope) (s : Cursor) :=
  if scope.isSome then Range.extra? s.tokens s.pos else none

def rangeBound (scope : Option Scope) (part : String) (extra? : Option Nat) : Parse Nat :=
  match scope, extra? with
  | some env, some extra => do
    let s ← get
    let n ← liftM (Range.value env.constants s (extra+1))
    modify fun t => {t with pos := t.pos + (extra+1)}
    return n
  | _, _ => numericBound scope part

/-- Interpret the bounds before deciding whether to enumerate the rows. -/
@[inline] def rangeOr (scope : Option Scope) (arity : Nat) (rows : Nat → Nat → α) (other : Parse α) : Parse α := do
  let fromZero := rangeMark (← peek)
  let s ← get
  let extra := if fromZero then none else boundExtra? scope s
  unless fromZero || explicitRange s.tokens (s.pos + (extra.getD 0 + 1)) do
    return ← other
  let lo ← if fromZero then pure 0 else rangeBound scope "start" extra
  let dots ← take
  unless arity == 1 do syntaxError dots "a static range binds one name"
  let hi ← rangeBound scope "limit" (boundExtra? scope (← get))
  return rows lo (hi + (dots.text == "..=").toNat)

def selection (scope : Option Scope) (tuple : Bool) (arity : Nat) : Parse (Array (Array String)) :=
  rangeOr scope arity rangeRows (table scope tuple arity)

/-- Stop at the selector so outer bindings cannot replace a new binder. -/
def loopHead (joined splice : Bool) : Parse Binders := do
  let start ← get
  expect "static"
  expect (if splice then "expand" else "for")
  let b ← binders joined
  expect "in"
  unless start.tokens.all (·.lexical) start.pos (← get).pos do
    syntaxError start.tokenAt "expected a literal static loop heading"
  return b

end Family

/-- A named catalog supplies its labels. Only a catalog written in this
    caller's file can also name the caller's operands. -/
def Family.Scope.ownsCatalog (s : Family.Scope) (start stop : Cursor) : Bool :=
  let first := start.tokenAt
  let key := if stop.pos == start.pos + 1 then first.text else
    String.join ((start.tokens.extract start.pos stop.pos).toList.map Token.text)
  let key := Source.labelPath (s.collection key)
  let codes := s.codes.atSite first.toSite
  let file := ((s.codes.owner? first.toSite).map (·.file) <|> s.codes.caller?).getD start.path
  match codes.namedRows? key with
  | some (.table t) => t.site.file == some file
  | _ => (codes.group? key).all (·.site.file == some file)

def Family.Binders.catalog (b : Family.Binders) (scope : Option Family.Scope)
    (start stop : Cursor) (rows : Array (Array String)) : Family :=
  let first := start.tokenAt
  let opening := Family.openingSite? start stop.pos
  let catalogSupplied := scope.any fun s => s.tracksSites && (opening.isSome || s.ownsCatalog start stop)
  let sites : FamilySites b.names :=
    if (scope.any (·.bindings?.isSome) || catalogSupplied) && Family.namedSource first.text then
      -- A placeholder may occupy both the position and a field.
      .common (some {toSite := opening.getD first.toSite}) (b.index?.filter (!b.fields.contains ·))
    else .common none none
  {b.family rows with sites,catalogSupplied}

def Family.Binders.select (b : Family.Binders) (scope : Option Family.Scope) : Parse Family := do
  let start ← get
  if scope.any (·.tracksSites) && start.tokenAt.text == "[" then
    return b.located (← Family.readLiteral Family.locatedValue b.fields.size)
  let rows ← Family.selection scope b.tuple b.fields.size
  return b.catalog scope start (← get) rows

def familyHeader (scope : Option Family.Scope) (splice := false) : Parse Family := do
  let b ← Family.loopHead scope.isSome splice
  b.select scope

end Vive.Surface.Frame
