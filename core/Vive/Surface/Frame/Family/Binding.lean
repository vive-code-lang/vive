-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Core.DeferredIndex
import Vive.Surface.Frame.Dimensions
import Vive.Surface.Frame.Family.Header
import Vive.Surface.Frame.Family.StaticWord
import Vive.Surface.Frame.Logical.Traversal
import Vive.Surface.Frame.Substitution
import Vive.Surface.Column
import Vive.Text.Scan

/-! Substitute one static row into a token sequence. A nested binder can
    shadow its enclosing name while its selector still sees that name. -/
namespace Vive.Surface.Frame

private def operandClose? (ts : Array Token) (i : Nat) : Option String := do
  let opening := ts[i-1]!
  if opening.text == "[" then
    guard (i == 1 || ts[i-2]!.line != opening.line ||
      ["=",":=","=>","return","fail","then","else","(","[",",",":"].contains ts[i-2]!.text || Column.selected ts (i-1))
    return "]"
  guard (opening.text == "(" && i ≥ 2)
  let head := ts[i-2]!.text
  guard (head == "." || Template.adjacent ts (i-2) && (Identifier.valid head || privateName head || head == ">"))
  return ")"

/-- A finite initializer, positional constructor or call can select
    its entire operand list. A subscript is still an ordinary expression. -/
def elementClose? (ts : Array Token) (i : Nat) : Option String := do
  guard (i > 0 && ts[i]!.text == "static" && ts[i+1]?.any (·.text == "for"))
  operandClose? ts i

def LocalMark.token (m : LocalMark) (t : Token) :=
  {t with text := privateSymbol t.text, role := m.spelling?.elim t.role .spelling}

namespace RowBinding

structure WorkerMask where
  types : Std.HashSet Nat
  names : List String

structure Scope where
  column : Nat
  binder : Nat
  selector : Nat
  body : Nat
  outer : Substitution.Bindings
  inner : Substitution.Bindings
  end? : Option Nat
  depth : Nat
  worker? : Option WorkerMask := none

private def selectorEnd (ts : Array Token) (start : Nat) :=
  match ts[start]?.map (·.text) with
  | some "[" => Template.bracketEnd ts start 0
  | _ => (Family.Range.dots? ts start).elim (start+1) fun dots => Family.Range.next ts (dots+1)

/-- A complete binder owns its scope. A fragment can put another
    pair of braces around a supplied hole. Unless bound separately,
    both spellings select the explicit, bare or protected column. -/
@[inline] def cellKey (env : Substitution.Bindings) (key : String) :=
  if key.front == '{' && !env.contains key then
    let name := (key.dropWhile (· == '{')).takeWhile (· != '}')
    let hole := "{" ++ name ++ "}"
    if env.contains hole then hole else if env.contains name then name else "`" ++ name ++ "`"
  else key

private def overlaps (env : Substitution.Bindings) (key : String) :=
  env.contains (cellKey env key)

private def shadow (env : Substitution.Bindings) (name : String) :=
  if name.startsWith "{" then env.insert name name else env.erase name

def interpolated (sources : Array RowOrigin) (t : Token) :=
  sources[t.sourceLine-1]?.any fun row =>
    row.lookup (t.sourceColumn-1) false fun first width offset =>
      row.fragment.any fun origin =>
        let start := origin.positions.suffix first
        let hole := (start.take width).toString
        offset == 0 && start.front == '{' && (origin.holeInput? row.caller hole).any (fun name =>
          (row.caller[name]?).all fun value => value.length ≤ t.text.length) ||
          (origin.copiedHole? hole offset).any (·.spelling?.isSome)

/-- A protected syntax formal consumes its braces. The caller can
    still supply a bare column in a worker header or a label. -/
private def suppliedName (sources : Array RowOrigin) (t : Token) :=
  interpolated sources t || sources[t.sourceLine-1]?.any fun row =>
    if let .bound key (some arg) offset := row.token t.sourceColumn then
      offset == 0 && key.front == '{' && !arg.declared || (arg.holes.lookup offset).isSome
    else false

private def shadowsRole (env : Substitution.Bindings) (name : String) :=
  env.contains name || env.contains ("{" ++ name ++ "}")

/-- A static value can cross many later workers. Read the full
    signature only if the row can shadow one of its names. -/
private def overlapsWorker (ts : Array Token) (head : Nat) (env : Substitution.Bindings) : Bool := Id.run do
  let line := ts[head]!.line
  let mut depth := 0
  for j in [head+1:ts.size] do
    let t := ts[j]!
    if t.line != line then return depth != 0 || Logical.Rows.continued ts j
    if t.text == ".." || j == head+1 && t.text == ":" then return true
    let mark := Logical.Rows.singleByte t.text
    if mark == Lexer.ascii '(' || mark == Lexer.ascii ')' || mark == Lexer.ascii ':' || mark == Lexer.ascii ',' then
      depth := Logical.Rows.depthAfter t.text depth
    else
      if t.text == "=>" then return false
      if t.text.front == '`' || shadowsRole env t.placeKey.text then return true
      if ts[j-1]!.text != ":" && Logical.implicitRole ts j then return true
  return false

/-- The header that binds a name can differ from the file supplying
    its selected cell. Ordinals have a header and no cell site. -/
structure Lexical where
  rows : Array RowOrigin := #[]
  headers : RowHeaders := []
  supplied : RowSlots := []
  workerRoles : Array Token → List (String × String) := fun _ => []
  cells : RowSites := none

/-- A helper's literal stays in its definition. Inputs supplied to
    the enclosing directive can still pass through that helper. -/
def visible (rows : Array RowOrigin) (headers : RowHeaders) (id : String × Nat)
    (key : String) : Bool := Id.run do
  let some (_,line) := headers.find? (·.1.contains key) | return true
  let some binder := rows[line-1]? | return true
  if binder.statement? == some id then return true
  return binder.fragment.any fun f => f.keys.fold (init:=false) fun kept _ input =>
    kept || input.modules.any fun (_,m) => m.inputs?.any (·.definition == id)

/-- A forwarded role is read at the range. Its parameter and offset
    identify the same operand as a written use. -/
@[inline] def operand (row : RowOrigin) (t : Token) : TokenOrigin :=
  match t.part with
  | .argument _ key offset => .bound key (row.fragment.bind (·.keys[key]?)) offset
  | _ => row.token t.sourceColumn

/-- A body binder may have the spelling of an earlier argument. It
    cannot supply that argument's occurrence in a later default. -/
def Lexical.precedes (lex : Lexical) (t : Token) (site? : Option (String × Nat)) :=
  site?.any fun site => lex.rows[t.sourceLine-1]?.any fun row =>
    ((operand row t).parameters row).any (fun arg => arg.1 == site)

/-- A column body reads the input that names it. Follow whole bare
    aliases to that input, stopping at an earlier selection. -/
def Lexical.namesInput (lex : Lexical) (t : Token) (site : String × Nat) (slot : String) : Bool := Id.run do
  let some row := lex.rows[t.sourceLine-1]? | return false
  let source := operand row t
  let prior := source.parameters row
  if row.statement? == some site then
    if let .bound input _ 0 := source then
      if input == slot then return true
  if (row.statement? != some site || prior.head?.any (·.1 != site)) &&
      source.receivers.lookup site == some slot &&
      !prior.any (fun (owner,input?) => owner == site && input?.all (· == slot)) then return true
  for (owner,input?) in prior do
    if owner == site then
      let some input := input? | return false
      if input.front == '{' then return false
      if input == slot then return true
  return false

def Lexical.namesColumn (lex : Lexical) (t : Token) (line : Nat) (key : String) :=
  (lex.rows[line-1]?.bind (·.statement?)).any fun site =>
    ((lex.supplied.lookup line).bind (·.lookup key)).any (lex.namesInput t site)

def Lexical.before (lex : Lexical) (t : Token) (key : String) :=
  (lex.headers.find? (·.1.contains key)).any fun (_,line) =>
    lex.precedes t (lex.rows[line-1]?.bind (·.statement?)) && !lex.namesColumn t line key

/-- A supplied column cannot reinterpret an independent operand
    merely because the two inputs contain the same word. -/
def Lexical.sibling (lex : Lexical) (t : Token) (i : Nat) (key : String) : Bool := Id.run do
  if lex.supplied.isEmpty then return false
  let some (_,line) := lex.headers.find? (·.1.contains key) | return false
  let some formal := (lex.supplied.lookup line).bind (·.lookup key) | return false
  let some owner := lex.rows[line-1]?.bind (·.statement?) | return false
  let trail := Id.run do
    if let .composed marks := t.role then
      if let some (.via _ uses) := (marks.lookup i).bind (·.pending?) then
        if uses.any (·.1 == owner) then return uses
    let some row := lex.rows[t.sourceLine-1]? | return []
    return (operand row t).supplies row
  -- A generated default operand can precede its named supplier.
  let some (_,input) := trail.find? (fun (site,slot) => site == owner && !slot.isEmpty) | return false
  if key.front == '{' then return Family.roleKey input != Family.roleKey formal
  if formal.front == '{' then return !trail.contains (owner,formal)
  return !trail.any (fun (site,slot) => site == owner && Family.unbraced slot == formal)

def Lexical.foreign (lex : Lexical) (t : Token) (key : String) :=
  ((ownerAt? lex.rows t.toSite).bind (·.inputs?)).any fun provider =>
    !visible lex.rows lex.headers provider.definition key

def Lexical.free (lex : Lexical) (t : Token) (key : String) (i : Nat := 0) :=
  lex.sibling t i key || lex.before t key || lex.foreign t key

@[inline] private def hasColumn (has : String → Bool) (key : String) :=
  let name := Family.roleKey key
  let bound := fun k => has k || has ("{" ++ k ++ "}")
  bound name || bound ("`" ++ name ++ "`")

/-- A hole in a parameter can request the surrounding column.
    A body hole requires an input supplied from that column's scope. -/
def Lexical.suppliedColumn (lex : Lexical) (provider : StatementInputs) (key : String) :=
  let target := Family.roleKey key
  provider.parameter || provider.caller.fold (init:=false) fun found name value =>
    found || Family.roleKey value == target && (provider.find? name).any fun arg =>
      let issuer? := arg.supplier? <|> do
        guard (Family.inBraces name)
        let peer ← provider.find? ("`" ++ Family.unbraced name ++ "`")
        guard (peer.text == value)
        peer.supplier?
      issuer?.all (fun id => visible lex.rows lex.headers id key)

def Lexical.unsupplied (lex : Lexical) (t : Token) (key : String) :=
  ((ownerAt? lex.rows t.toSite).bind (·.inputs?)).any fun provider =>
    !visible lex.rows lex.headers provider.definition key &&
      (!lex.suppliedColumn provider key ||
        !provider.parameter && !t.text.contains '{' && !hasColumn provider.caller.contains key &&
          !((lex.headers.find? (·.1.contains t.text)).bind fun (_,line) =>
            lex.rows[line-1]?.bind (·.statement?)).any (· == provider.definition))

/-- Each rendered private symbol has one extra terminal character. -/
private def component (t : Token) (i : Nat) : Token :=
  let off := if t.text.contains Identifier.privatePrefix.front then
      i - ((t.text.take i).splitOn Identifier.privatePrefix).length.pred
    else i
  match t.part with
  | .argument parent role start => {t with part := .argument parent role (start+off)}
  | _ => {t with sourceColumn := t.sourceColumn+off}

/-- A component can arrive through a helper's default, a written
    argument or a forwarded path. Use its own supplying column. -/
def Lexical.excludes (lex : Lexical) (t : Token) (i : Nat) (name key : String) : Bool :=
  !lex.headers.isEmpty && !privateName name && !name.contains '{' &&
    lex.free (if i == 0 then t else component t i) key i

def Lexical.binding? (lex : Lexical) (env : Substitution.Bindings) (t : Token)
    (i : Nat) (name key : String) :=
  (env[key]?).filter fun _ => !lex.excludes t i name key

/-- Render the holes in source order. Unbound private names keep their
    new positions for the next static row. Inserted text is never rescanned. -/
@[specialize] def compose (t : Token) (holes : LocalMarks)
    (plain : String → String) (slot : Nat → LocalMark → String → String × Bool) : Token := Id.run do
  let mut pos := 0
  let mut text := ""
  let mut pending := []
  for (start,mark) in holes do
    -- A forwarded name can carry marks from the default that
    -- assembled it. Its complete hole consumes those pieces.
    if start < pos then continue
    let src := t.text.toSubstring.drop pos
    text := text ++ plain (src.take (start-pos)).toString
    let (value,keep) := slot start mark (((src.drop (start-pos)).take mark.width).toString)
    -- A later header may bind the very input that supplied this
    -- component. Keep the first supplier and the new bounds together.
    let carried? := if keep then some mark else do
      guard (mark.width < t.text.length)
      let some (.via issuer uses) := mark.pending? | none
      let site ← issuer <|> uses.getLast?.map Prod.fst
      return {mark with pending? := some (.via (some site) uses)}
    if let some m := carried? then pending := (text.length,{m with width := value.length}) :: pending
    text := text ++ value
    pos := start+mark.width
  let role := if pending.isEmpty then .ordinary else .composed pending.reverse
  return {t with role,text := text ++ plain (t.text.drop pos)}

/-- An exact wrapped input supplies the key itself. An interpolation
    of a plain input can select a separate brace binding. -/
def markedKey (mark : LocalMark) (name : String) :=
  if mark.spelling?.isNone then name
  else "{" ++ (mark.spelling?.filter privateName).getD name ++ "}"

/-- An inferred column can share the written prefix of a loop keyword.
    Keep the completed place as well as the keyword. -/
private def loopWord? (t value : Token) (holes : LocalMarks) : Option String := do
  let .composed [(0,m)] := value.role | none
  let (0,root) :: _ := holes | none
  guard (m.spelling?.any privateName && !privateName t.text)
  let word := t.text.take root.width ++ value.text.drop m.width
  guard (word matches "static" | "for" | "expand" | "in")
  return word

/-- Match a protected column to its input when the binder opens.
    A parameter read keeps the spelling in the issuing invocation. -/
private def Lexical.openUse? (lex : Lexical) (env : Substitution.Bindings)
    (t : Token) (i : Nat) (wrapped : String) (m : MarkScope) : Option MarkScope := do
  guard (wrapped.startsWith "{{")
  let (_,line) ← lex.headers.find? (·.1.contains wrapped)
  let header ← lex.rows[line-1]?
  let site ← header.statement?
  match m with
  | .delayed addr key =>
    let plan ← header.privateRoots.selected?
    guard (plan.address == addr)
    return .via none [(site,"{" ++ key ++ "}")]
  | .via id uses =>
    guard (env.contains wrapped && !uses.any (·.1 == site))
    let input ← (lex.supplied.lookup line).bind (·.lookup wrapped)
    guard (header.quotedInput input)
    let row ← lex.rows[t.sourceLine-1]?
    let start := (if i == 0 then t else component t i).sourceColumn
    let key ← ((row.token start).parameters row).findSome? fun (owner,key?) =>
      key?.filter fun key => owner == site && Family.inBraces key &&
        Family.roleKey key == Family.roleKey input
    return .via id ((site,key)::uses)
  | _ => none

/-- A printed initializer belongs to the first helper reading its
    parameter. That identity does not grant a later column address. -/
private def consumer? (row : RowOrigin) (column : Nat) :=
  ((row.token column).parameters row).head?.map Prod.fst

/-- A visible column of this invocation survives an unrelated
    enclosing declaration of its bare spelling. -/
private def Lexical.localColumn (lex : Lexical) (t : Token) :=
  let key := Family.parameterKey t
  key != t.text && lex.unsupplied t t.text &&
    (lex.headers.find? (·.1.contains key)).any fun (_,line) =>
      (lex.rows[line-1]?.bind (·.statement?)) == (lex.rows[t.sourceLine-1]?.bind (·.statement?))

private def Lexical.exact (lex : Lexical) (env : Substitution.Bindings)
    (t : Token) (i : Nat) (mark : LocalMark) (wrapped : String) : Bool := Id.run do
  if mark.spelling?.any privateName then return false
  let pending? := mark.pending?.map fun scope =>
    (lex.openUse? env t i wrapped scope).getD scope
  let actor := match pending? with
    | some (.syntaxInput id) => some id
    | some (.via id uses) => id <|> do
        let name := Family.unbraced wrapped
        guard ((name.front == '{' || env[wrapped]? == some wrapped) &&
          !privateName name && lex.headers.any fun (names,line) =>
            names.contains name && !lex.unsupplied t name || name.front == '{' && names.contains wrapped &&
              (lex.rows[line-1]?.bind (·.statement?)).any (fun site => uses.any (·.1 == site)))
        -- The initializer can be printed in the caller's row.
        -- A selected input still reads where its body would.
        let col := (if i == 0 then t else component t i).sourceColumn
        let row? := lex.rows[t.sourceLine-1]?
        if mark.pending? matches some (.via ..) then
          if let some (site,.selected _) := row?.bind (fun r => ((r.token col).uses r).head?) then
            return site
        uses.head?.map Prod.fst <|> row?.bind (consumer? · col)
    | _ => none
  let some site := actor | return false
  let address := cellKey env wrapped
  if address != wrapped && address.front != '`' then return false
  let some value := env[address]? | return false
  let name := Family.unbraced wrapped
  let quoted := name.front == '`'
  let available := !quoted || env.contains name
  if address != wrapped || !available then
    -- A helper's hole cannot turn a bare operand into a quoted column
    -- or a quote into a protected column. Keep an explicitly issued slot.
    let some (_,owner) := lex.headers.find? (·.1.contains address) | return true
    let some input := (lex.supplied.lookup owner).bind (·.lookup address) | return true
    if address != wrapped && input.front != '{' then return true
  if value == wrapped && i == 0 && name == t.text && lex.localColumn t then return false
  let selected := if value == wrapped then name else address
  let some (_,line) := lex.headers.find? (·.1.contains selected) | return available
  let some header := lex.rows[line-1]? | return available
  -- An unrelated enclosing quote cannot authorize a protected
  -- literal. A supplied column keeps its own operand.
  let input? := (lex.supplied.lookup line).bind (·.lookup selected)
  let sameScope := !quoted || available && (lex.headers.find? (·.1.contains name)).any fun (_,bound) =>
    let peer? := lex.rows[bound-1]?
    if header.statement? == peer?.bind (·.statement?) then true else
    -- A quote keeps its nearer column unless its supplier could
    -- read the enclosing slot or used that slot to name a column.
    if bound < line then input?.isNone else
      ((lex.supplied.lookup bound).bind (·.lookup name)).any fun input =>
        let owner? := (peer?.bind (·.input? input)).bind (·.owner? 0)
        (owner?.bind (·.inputs?)).any fun issuer =>
          if visible lex.rows lex.headers issuer.definition selected then false else
          !lex.supplied.any fun (j,slots) =>
            j < bound && (lex.rows[j-1]?.bind (·.statement?)) == some issuer.definition &&
              slots.any fun (_,input) => Family.roleKey input == Family.roleKey selected &&
                (issuer.find? input).any fun arg =>
                  arg.text == selected && arg.supplier?.all (fun id => visible lex.rows lex.headers id selected)
  if let some (.via _ uses) := pending? then
    let some input := input? | return sameScope
    if let some (_,key) := uses.find? (fun u => header.statement? == some u.1) then
      if input == key || input == Family.unbraced key then return false
      if input.front == '{' && key.front != '{' &&
          (quoted || name.front == '{' && key.front == '`') then return true
      if input.front == '{' && key.front == '{' && Family.roleKey input == Family.roleKey key then
        -- A quoted input supplies both spellings. Only the one written
        -- in this header names the selected column.
        return header.quotedInput key
    return sameScope && (header.statement? != some site || !(value == wrapped || env.contains name))
  return sameScope && header.statement? != some site

private def slotId (line : Nat) (key : String) :=
  Identifier.privatePrefix ++ "S" ++ toString line ++ "_" ++ key

private def slotKey (id : String) := "{" ++ id ++ "}"

private def callerColumn (row : RowOrigin) (key name : String) :=
  if name.startsWith privateStem && (row.fragment.bind (·.keys[key]?)).any (fun r => !r.marks.isEmpty)
  then privateSymbol name else name

/-- An enclosing declaration can fill this operand only if its
    supplier could read that column before the current row. -/
private def Lexical.earlierColumn (lex : Lexical) (row : RowOrigin) (input : String)
    (line : Nat) (key : String) :=
  (lex.headers.find? (fun (keys,i) => i < line && keys.contains key)).any fun h =>
    ((row.input? input).bind (·.supplier?)).all (fun id => visible lex.rows [h] id key)

/-- An operand names its most recent active declaration. Each use
    keeps the declaring invocation and the slot it wrote. -/
@[inline] private def Lexical.addressSite? (lex : Lexical) (env : Substitution.Bindings)
    (m : LocalMark) (t : Token) (stored := false) : Option (Nat × String × String) := do
  let some (.via issuer uses) := m.pending? | none
  uses.findSome? fun (owner,formal) =>
    let read := fun input => lex.supplied.findSome? fun (line,slots) => do
      let header ← lex.rows[line-1]?
      guard (header.statement? == some owner)
      -- A stored hole can refer to a supplied bare input. A declared
      -- local leaves that hole available to inner columns.
      if input != formal then
        guard (!header.caller.contains formal)
        guard (!stored || !(header.fragment.bind (·.keys[input]?)).any (·.declared))
      let (name,_) ← slots.find? fun (_,key) => key == input
      let selected := lex.earlierColumn header input line
      -- A literal declaration can fill an open quote or hole. If
      -- another input issues the same name or its protected form,
      -- each keeps its own address in either declaration order.
      let shared := fun key => lex.supplied.any (fun (i,other) => i != line &&
        other.any (fun (issued,peer) =>
          let header := lex.rows[i-1]?
          let same := fun actual => actual == key || actual == slotKey key
          (same issued || header.any (fun h => h.statement? == some owner && (h.caller[peer]?).any same)) &&
            !(header.bind (fun h => h.fragment.bind (·.keys.find? peer))).any (·.declared)))
      if input.front != '{' && name.front == '`' && header.caller[input]? == some name &&
          env.contains (slotKey name) && !lex.unsupplied t (slotKey name) then
        guard (selected name || shared name)
      let mut declaration := line
      if stored && input.front != '{' && ((Family.unbraced name).front == '`' ||
          input != formal && name.front == '{' && header.caller[input]? == some name) then
        let actual := (header.caller[input]?).getD name
        let row ← lex.rows[t.sourceLine-1]?
        unless selected (callerColumn header input actual) ||
            ((row.token t.sourceColumn).parameters row).contains (owner,some input) ||
            input == formal && input.front != '`' && (header.input? input).bind (·.supplier?) == some owner ||
            shared name do
          -- An alias can copy this invocation's earlier selection.
          -- A filled caller hole can also bind a later literal of its own role.
          let key := Family.unbraced actual
          let filled := actual.front == '{' && (selected key || selected ("`" ++ key ++ "`"))
          guard (filled || input == formal && (header.input? input).any (fun arg =>
            ((arg.parameters.lookup 0).getD []).any fun (site,use) => site == owner && use matches .selected (some _)))
          if filled && name == actual && Source.memberName key == Family.roleKey input then
            if let some (_,inner) := lex.headers.find? (·.1.contains actual) then
              if inner > line && (lex.rows[inner-1]?.bind (·.statement?)) == some owner then
                declaration := inner
      let id := slotId declaration name
      guard (env.contains (slotKey id))
      return (declaration,name,id)
    read formal <|> do
      -- Try this invocation's bare input before following an older supply.
      guard (formal.front == '{' && (stored || issuer.isSome))
      if !stored && issuer == some owner then
        guard ((lex.rows[t.sourceLine-1]?).all fun row =>
          row.statement? != some owner || (consumer? row t.sourceColumn).any (· != owner))
      read (Family.unbraced formal)

private def Lexical.address? (lex : Lexical) (env : Substitution.Bindings)
    (m : LocalMark) (t : Token) (stored := false) : Option String :=
  (lex.addressSite? env m t stored).map (·.2.2)

private def choice (lex : Lexical) (env : Substitution.Bindings) (t : Token) (i : Nat)
    (mark : LocalMark) (key : String) :=
  let requested := markedKey mark key
  if lex.exact env t i mark requested then key else Id.run do
    -- A later input can also supply the written name of a private
    -- column. Resolve a joined component like the same whole hole.
    unless privateName key && !env.contains requested do return requested
    let some label := mark.spelling? | return requested
    let wrapped := "{" ++ label ++ "}"
    unless env.contains label && env.contains wrapped do return requested
    let some (_,line) := lex.headers.find? (fun (h : Array String × Nat) => h.1.contains label) | return requested
    -- A supplied name can refer to an enclosing hole. A new spelling
    -- introduced later cannot redirect a bound private column.
    if env.contains key && !lex.headers.any (fun h => h.2 ≤ line && h.1.contains wrapped) then
      return requested
    let slot := lex.rows[line-1]?.bind (fun row => row.caller[label]?)
    return if slot.map privateSymbol == some key &&
      !lex.unsupplied (if i == 0 then t else component t i) wrapped then wrapped else requested

private def columnLine? (key : String) : RowHeaders → Option Nat
  | [] => none
  | (names,line)::rest => if names.contains key then some line else columnLine? key rest

/-- A component can read its own column beside a protected name from
    another scope. A self-binding still masks the enclosing column. -/
private def Lexical.localPeer? (lex : Lexical) (env : Substitution.Bindings) (t : Token)
    (i : Nat) (key : String) : Option String := do
  guard (!lex.headers.isEmpty && key.front == '{' && (env[key]?).any (· != key))
  let bare := Family.unbraced key
  let peer := if env.contains bare then bare else "`" ++ bare ++ "`"
  guard (env.contains peer)
  let part := if i == 0 then t else component t i
  -- Keep a stored selection of this exact protected column.
  if let .composed marks := t.role then
    guard (!(marks.lookup i).any fun m => m.spelling? == some bare && m.pending? matches some (.via none (_::_)))
  guard (lex.free part key i && !lex.free part peer i)
  -- A supplied alias can spell the same name here. Only a local
  -- declaration can replace the inaccessible protected column.
  if let some line := columnLine? peer lex.headers then
    guard (((lex.supplied.lookup line).bind (·.lookup peer)).isNone)
  return peer

private def Lexical.selectedKey (lex : Lexical) (env : Substitution.Bindings) (t : Token) (i : Nat)
    (requested : String) :=
  let key := cellKey env requested
  (lex.localPeer? env t i key).getD key

def composed (env : Substitution.Bindings) (t : Token) (holes : LocalMarks) (lex : Lexical := {}) :=
  let value := compose t holes (fun part => if part.contains '{' then bindName env part else part)
    fun i mark key =>
      let binder := lex.selectedKey env t i (choice lex env t i mark key)
      match lex.binding? env t i key binder with
      | none =>
        -- Keep the written offsets for suffixes of a newly private root.
        let root := if i == 0 && mark.width < t.text.length then mark.spelling?.filter privateName else none
        (root.getD key,true)
      | some value =>
        if binder.front == '{' && binder == value then (key,true)
        else (Substitution.spelling (key != t.text) value,false)
  (loopWord? t value holes).elim value fun word => {value with text := word,role := .privateWord value.text}

def explicitKey? (env : Substitution.Bindings) (t : Token) :=
  let key? := match t.role with
    | .composed [(0,m)] =>
      if m.width == t.text.length && m.spelling?.any privateName && env.contains (markedKey m t.text) then
        some (markedKey m t.text)
      else Family.wholeHole? t
    | _ => none
  key?.filter env.contains

/-- The nearest column inside a worker can shadow its formal.
    A range names the public role, including an explicitly protected place. -/
@[specialize] def workerColumn? (headers : RowHeaders) (has : String → Bool)
    (name slot : String) (w : WorkerRead) : Option String :=
  headers.findSome? fun (keys,line) => do
    guard (w.line ≤ line)
    let visible := fun key => keys.contains key && has key
    if visible slot then return slot
    if let some alias := w.alias?.filter visible then return alias
    if visible name then return name
    if w.alias?.isSome && visible ("`" ++ name ++ "`") then return "`" ++ name ++ "`"
    none

def requestedKey? (lex : Lexical) (env : Substitution.Bindings) (t : Token) :=
  let key := explicitKey? env t
  if lex.headers.isEmpty then key else
    key.filter fun k => if let .composed [(0,m)] := t.role then !lex.exact env t 0 m k else true

def firstKey (env : Substitution.Bindings) (t : Token) (lex : Lexical := {}) :=
  match t.role with
  | .composed ((0,m) :: _) => match requestedKey? lex env t with
    | some key => key
    | none => if (lex.binding? env t 0 t.text t.text).isSome then t.text else choice lex env t 0 m (t.text.take m.width)
  | .privateWord key formal => (formal.bind (workerColumn? lex.headers env.contains t.text key)).getD key
  | _ => t.text

/-- An unselected private place keeps its keyword spelling. -/
@[inline] def bound? (env : Substitution.Bindings) (t : Token) (lex : Lexical := {}) : Option Token :=
  match t.role with
  | .privateWord .. => env[firstKey env t lex]?.map fun text => {t with text,role := .ordinary}
  | _ =>
    let text := bindName env t.text
    if text == t.text then none else some {t with text}

@[inline] def token (env : Substitution.Bindings) (t : Token) (lex : Lexical := {}) :=
  match t.role with
  | .composed parts =>
    -- An inner directive can bind the complete name built by an outer row.
    let key := (requestedKey? lex env t).getD t.text
    match lex.binding? env t 0 t.text key with
    | some text =>
      if key != t.text && key == text then t else
      let masked := key == t.text && (explicitKey? env t).any (fun k => env[k]? == some k)
      {t with text := if masked then "{" ++ text ++ "}" else text,role := .ordinary}
    | none => composed env t parts lex
  | _ => (bound? env t lex).getD t

/-- The selector reads the outer row. A literal separator or binder
    that overlaps with that row keeps its own spelling. -/
private def nestedScope (ts : Array Token) (i : Nat) (outer : Substitution.Bindings) : Option Scope := do
  let keyword ← ts[i+1]?
  if FamilyDirective.operation ts i == "let" then
    let slot ← ts[FamilyDirective.binderHead ts i+1]?
    guard (slot.text == "{" || overlaps outer (Family.parameterKey slot))
    let (key,s) ← (StaticWord.binder "" ts i).toOption
    guard (overlaps outer key)
    return ⟨ts[i]!.column-1,i+1,s.pos,StaticWord.lineEnd ts ts[i]!.line s.pos,outer,shadow outer key,none,0,none⟩
  let op := if keyword.text == "for" || keyword.text == "expand" then keyword.text else (token outer keyword).text
  guard (op == "for" || op == "expand")
  let parse := fun tokens pos =>
    (Pass.finish (Family.binders true (written := true) <* expect "in") {path := "",tokens,pos}).toOption
  let (head,start) ← ((parse ts (i+2)).map fun (head,cursor) => (head,cursor.pos)) <|> do
    let stop ← Family.loopSeparator? ts (i+2) (fun t => (token outer t).text == "in")
    let fields := (ts.extract (i+2) stop).push {ts[stop]! with text := "in"}
    let (head,_) ← parse fields 0
    return (head,stop+1)
  let names := head.names.filter (overlaps outer)
  let mark := ts[start-1]!
  guard (!names.isEmpty || mark.text == "in" && (bound? outer mark).isSome)
  let inner := names.foldl shadow outer
  let close := if i > 0 && op == "for" then operandClose? ts i else none
  let stop := close.bind fun c => elementEnd? ts start [c]
  return ⟨ts[i]!.column,i+2,start,selectorEnd ts start,outer,inner,stop,0,none⟩

private def workerHead? (ts : Array Token) (i : Nat) (env : Substitution.Bindings) : Option Nat := do
  let word := (token env (← ts[i+1]?)).text
  if word == "fn" then return i+1
  guard (word == "move" && ts[i+2]?.any (fun t => (token env t).text == "fn"))
  return i+2

@[inline] private def workerExtent (ts : Array Token) (i head : Nat) :=
  let start := i - Logical.Calls.through i (fun j => ts[i-1-j]!.line == ts[i]!.line) 0
  let column := ts[start]!.column
  let stop := Logical.Rows.stop ts head ts.size
  (start,column,stop,ts[stop]?.any (·.column > column))

/-- A matching delimiter ends an inline selection. An indented scope
    ends only at the beginning of a logical row. -/
def active (ts : Array Token) (i : Nat) (t : Token) : List Scope → List Scope
  | [] => []
  | stack@(s :: rest) =>
    match s.end? with
    | some stop => if stop == i then active ts i t rest else stack
    | none =>
      if s.depth == 0 && i >= s.body && t.column <= s.column && t.line != ts[i-1]!.line then
        active ts i t rest
      else
        let depth := Logical.Rows.depthAfter t.text s.depth
        if depth == s.depth then stack else {s with depth} :: rest

/-- Move a whole physical line by the same amount. A continuation
    starting near the left margin may have less indentation to remove. -/
def dedentFrom (ts : Array Token) (removed i prior : Nat) (out : Array Token) :=
  if h : i < ts.size then
    let t := ts[i]
    let shift := if i != 0 && ts[i-1].line == t.line then prior else min removed (t.column-1)
    let next := if shift == 0 then t else {t with column := t.column-shift}
    dedentFrom ts removed (i+1) shift (out.push next)
  else out
termination_by ts.size-i

def dedent (ts : Array Token) (removed : Nat) :=
  if removed == 0 then ts else dedentFrom ts removed 0 0 (Array.mkEmpty ts.size)

/-- Static bodies omit the sentinel expected by the declaration reader. -/
private def localInBody (env : Substitution.Bindings) (ts : Array Token) (i : Nat) :=
  let line := ts[i]!.line
  let first := i - Logical.Calls.through i (fun j => ts[i-1-j]!.line == line) 0
  let last := Logical.Calls.through ts.size (fun j => ts[j]!.line == line) (i+1)
  let row := (ts.extract first last).push (ts[i]!.toSite.token "<eof>")
  localLabel row (i-first) fun j => (j+1,(token env row[j]!).text)

@[specialize] private def staticHeader (ts : Array Token) (read : Token → Token) : Nat → Bool
  | 0 => false
  | j+1 =>
    let head := read ts[j]!
    Logical.Calls.loopHead head (ts[j+1]?.map read) || head.text != "in" && staticHeader ts read j

/-- A private slot may come from a bare or a protected column. A quoted
    operand selects the slot only when the supplying fragment bound that
    spelling. A forwarded name may have an earlier supplier than this row. -/
def protectedLiteral (sources : Array RowOrigin) (t : Token) (key : String) :=
  key.front == '`' && !sources[t.sourceLine-1]?.any fun row =>
    match (row.owner? t.sourceColumn).bind (·.inputs?) with
    | some owner => (owner.find? key).isSome
    | none => row.fragment.any (·.keys.contains key)

/-- Only an exactly quoted key can supply a quoted root after `in`. A label
    precedes a single colon. In `fn:Sig:T`, Sig names a signature. -/
def memberSite (sources : Array RowOrigin) (env : Substitution.Bindings) (ts : Array Token) (i : Nat) :=
  let after := i > 0 && match ts[i-1]!.text with
    | "." | "::" => true
    | "in" =>
      let name := ts[i]!.operandName.text
      protectedLiteral sources ts[i]! name && !env.contains name &&
      (Family.Range.dots? ts i).isNone && staticHeader ts id (i-1)
    | _ => false
  after || (ts[i+1]?.any (·.text == ":") &&
    !(i > 0 && (Substitution.procedureHead ts[i-1]!.text || ts[i-1]!.text == ":")) && !localInBody env ts i)

/-- Raw expansion can already have replaced an explicit hole by the
    name of a surrounding binder. Preserve that substitution across
    the later statement expansion, even when the two names agree. -/
def literal (sources : Array RowOrigin) (env : Substitution.Bindings) (ts : Array Token) (i : Nat) (t : Token) :=
  t.isDelimiter || !(t.role matches .composed _) && !t.text.contains '{' && memberSite sources env ts i &&
    if t.role matches .spelling _ then !suppliedName sources t
    else !privateName t.text && !sources[t.sourceLine-1]?.any fun row =>
      row.lookup (t.sourceColumn-1) false fun first width offset =>
        offset == 0 || row.fragment.any fun origin =>
          (origin.copiedHole? (sourceSlice origin.source first width origin.positions) offset).isSome

/-- Offsets count characters, including the terminal of each private address.
    Text between holes is literal, even when it spells a local name. -/
@[specialize] private def foldHoles (t : Token) (f : α → Nat → String → α) (init : α) : α := Id.run do
  let s := t.text
  if s.front == '"' then return init
  let first := if s.front == '`' then (Substitution.quotedEnd s '`' 0).byteIdx else 0
  let mut out := init
  for pos in [first:s.utf8ByteSize] do
    if Lexer.byteAt s pos != Lexer.ascii '{' then continue
    let stop := Substitution.holeEnd s ⟨pos⟩
    if s.get stop == '}' then
      let i := if s.utf8ByteSize == s.length then pos else (s.extract 0 ⟨pos⟩).length
      out := f out i (s.extract ⟨pos⟩ (s.next stop))
  return out

/-- An inaccessible braced key must not hide a visible bare key or slot.
    Otherwise defer the token with all its source offsets intact. -/
@[inline] def Lexical.columns (lex : Lexical) (env : Substitution.Bindings) (t : Token) :=
  -- A complete private address carries a spelling. Pending suffixes
  -- use a composed role so each hole can retain its own origin.
  if lex.headers.isEmpty || (t.role matches .spelling _) && t.text.front == Identifier.privatePrefix.front then env else
    let select := fun (env : Substitution.Bindings) (i : Nat) (key : String) =>
      let chosen := cellKey env key
      let part := if i == 0 then t else component t i
      if key.front != '{' || !env.contains chosen || !lex.unsupplied part chosen then
        if i == 0 && (lex.localPeer? env t 0 chosen).any (fun k => t.text == key || t.text == k) then
          env.erase chosen else env
      else
        let bare := Family.unbraced chosen
        if bare != chosen && env.contains bare && !lex.free part bare then env.erase chosen
        else
          let view := (env.erase chosen).erase bare
          let quote := "`" ++ bare ++ "`"
          if view.contains quote && lex.free part quote then view.erase quote else view
    if Family.bracedName t.text then select env 0 t.text
    else if t.text.contains '{' then
      let marks := match t.role with | .composed parts => parts | _ => []
      foldHoles t (fun view i key =>
        if (marks.lookup i).any (fun m => m.spelling?.any privateName) then view else select view i key) env
    else match t.role with
      | .composed [(0,m)] => if m.width == t.text.length then select env 0 (firstKey env t) else env
      | _ => env

@[inline] def Lexical.literal (lex : Lexical) (env : Substitution.Bindings) (ts : Array Token) (i : Nat) (t : Token) :=
  RowBinding.literal lex.rows env ts i t || !lex.headers.isEmpty && match t.role with
  | .ordinary => !t.text.contains '{' && lex.free t t.text
  | .spelling _ | .privateWord .. => lex.before t (firstKey env t lex)
  | .composed [(0,m)] => m.width == t.text.length && !t.text.contains '{' &&
      let key := cellKey env (firstKey env t lex)
      if privateName t.text then lex.before t key else lex.free t key
  | _ => false

/-- The first part of a name supplies its scope. In `{provider}_read`
    that is the selected cell, in `read_{kind}` it is the template. -/
def locate (sites : RowSites) (env : Substitution.Bindings) (source t : Token)
    (lex : Lexical := {}) : Token := Id.run do
  if sites.isNone && source.text != ".." then return t
  let key := firstKey env source lex
  if roleMarker key && key == t.text then
    let cells := env.toList.map fun (name,value) => (name,value,sites.get? name)
    return {t with role := t.role.recordRange (.select cells lex.headers lex.supplied)}
  let leading := key.front == '{' || (source.role matches .composed ((0,_)::_))
  let key := if key.front == '{' then lex.selectedKey env source 0 key else key
  let some name := env[key]? | return t
  if !leading && name != t.text then return t
  if (source.role matches .composed _) && lex.excludes source 0 source.text key then return t
  let some origin := sites.get? key | return t
  let role := if leading && name != t.text then t.role else
    match origin.role with
    | .privateWord key formal => .privateWord key formal
    -- A private root keeps the label without transferring a constructor name.
    | .spelling name => .composed [(0,⟨t.text.length,some name,none⟩)]
    | .catalog place cell => .catalog place cell (origin.indices?.getD [])
    | .ordinary => origin.indices?.elim t.role TokenRole.indexed
  let result := {t.atCell origin.toSite with role}
  if leading && name != t.text then
    let owner? := assemblyAt? lex.rows source.toSite <|> do
      -- Selecting a field or index leaves the supplied root intact.
      guard (!(t.text.startsWith name && ((t.text.toSubstring.drop name.length).front matches '.' | '[')))
      ((ownerAt? lex.rows source.toSite).bind (·.inputs?)).map (·.definition)
    if let some owner := owner? then return {result with part := .assembled owner.1 owner.2 t.ordinal}
  return result

/-- A qualifier may be grouped with any of its fields. -/
private def catalogSuffix (env : Substitution.Bindings) (ts : Array Token) (i groups : Nat) (value : String) : Bool :=
  if h : i < ts.size then
    match ts[i].text with
    | "::" => true
    | "." =>
      let projection := (value.back == ')' || value.contains ':') && ts[i+1]?.any fun t =>
        let member := if privateName t.text || t.text.contains '{' then token env t else t
        member.unquoted.text matches "mask" | "bits"
      (!projection && !Core.ByteLiterals.quoted value && !value.contains '[') ||
        catalogSuffix env ts (i+2) groups value
    | ")" => groups > 0 && catalogSuffix env ts (i+1) (groups-1) value
    | _ => false
  else false
termination_by ts.size-i

/-- A value projection can select a literal, a code member or an indexed place. -/
def catalogOperand (env : Substitution.Bindings) (ts : Array Token) (i : Nat) (value : String) :=
  let groups := Logical.Calls.through i (fun n => ts[i-1-n]!.text == "(") 0
  let first := i-groups
  let query := first > 0 && (ts[first-1]!.text == "as" ||
    (groups > 0 && (ts[first-1]!.operandName.text matches "nameof" | "maskof")))
  query || catalogSuffix env ts (i+1) groups value

private def boundary (word : String) := word matches ":" | ".." | ":=" | "=" | "=>" | ";"

/-- Search outward from the argument for a type application, a local
    declaration or a worker header. Skip balanced groups in earlier
    dimensions, but stop inside value arguments. -/
def inType (env : Substitution.Bindings) (ts : Array Token) (i : Nat) (follows := false) : Bool := Id.run do
  unless i ≥ 2 do return false
  let prev := ts[i-1]!.text
  let argument := prev matches "[" | "<" | "," | "&"
  unless argument || prev == ":" || prev == ".." do return false
  let mut groups := 0
  for n in [:i] do
    let j := i-1-n
    let t := ts[j]!
    if t.text == ")" then groups := groups+1
    if t.text == "(" then
      if groups == 0 then return false
      groups := groups-1
    if boundary t.text then
      -- An assignment supplies a value. An earlier worker cannot type it.
      if t.text == "=" then return false
      if t.text == ":" && j > 0 && localInBody env ts (j-1) then return true
      break
    if argument && j > 0 && (Parser.applicationEnd ts j ts[j-1]! t).any (i < ·) then return true
  let rhs := i - Logical.Calls.through i (fun j =>
    !(ts[i-1-j]!.text matches ":=" | "=>" | ";" | "<indent>" | "<dedent>")) 0
  unless rhs > 0 && ts[rhs-1]!.text == ":=" do return false
  let some head := workerHead? ts (rhs-1) env | return false
  let (_,_,stop,nested) := workerExtent ts (rhs-1) head
  return i < stop && Logical.Layout.Line.headerBody (ts.extract head stop) 1 (follows || nested)

/-- Application lookahead treats explicit counts as numbers. Preserve
    offsets so the selected counts still refer to the original tokens. -/
def typeShape (ts : Array Token) (counts : Array Dimension.Count) : Array Token := Id.run do
  let mut out := ts
  for c in counts do
    if c.owner != c.first then
      for j in [c.first:c.stop] do out := out.set! j (ts[j]!.toSite.token "1")
  return out

/-- A layout instruction takes a place and a type. The last statement
    already has its row limit. A test stops before the inline branch. -/
def layoutOperand? (ts : Array Token) (j : Nat) (last? : Option Nat := none)
    (supplied? : Nat → Option Nat := fun _ => none) : Option (Nat × Nat) := do
  let arg ← if j+3 < ts.size && ts[j]!.text == "type" && ts[j+1]!.text == "." &&
      (Source.LayoutQuery.fromOp? ("type." ++ ts[j+2]!.text)).isSome then some (j+3) else supplied? j
  let stop := last?.getD (Logical.Calls.segmentEnd ts j (some j))
  let first := if ts[arg]!.text == "(" then
      (Logical.Calls.through stop (fun k => ts[k]!.text != ",") (arg+1))+1
    else Logical.Calls.through stop (Logical.Calls.adjacent ts) (arg+1)
  return (first,stop)

/-- Index type positions while crossing complete applications as units.
    A declaration can annotate several groups before its initializer.
    Other colons can label values. -/
def argumentSites (ts : Array Token) (header : Nat) (indented : Bool) : Array Bool :=
  scan header false 0 #[]
where
  scan (i : Nat) (annotation : Bool) (stop : Nat) (sites : Array Bool) : Array Bool :=
    if h : i < ts.size then
      if i < stop then scan (i+1) false stop (sites.set! i true) else
      let t := ts[i]
      if t.text == ":=" && Logical.Layout.Line.functionBody ts (i+1) indented then
        let row := ts.extract (i+1) ts.size
        let end_ := (row.findIdx? (fun token => token.text matches "=>" | "<indent>")).getD row.size
        let first := if row[0]!.text == "move" then 2 else 1
        let names := Logical.workerNames row first
        let sites := names.annotations.foldl (fun marked j =>
          (if marked.isEmpty then Array.replicate ts.size false else marked).set! (i+1+j) true) sites
        scan (i+1+end_) false 0 sites
      else
      let annotation := match t.text with
        | ":=" | "=" | "=>" => false
        -- A default ends one annotation inside a still-active worker.
        | ":" => annotation || inType {} ts (i+1) indented
        | _ => annotation
      let stop := if t.text == "<" && !annotation && i > 0 then
        (Parser.applicationEnd ts i ts[i-1]! t).getD 0 else 0
      let sites := if annotation || i < stop then
        (if sites.isEmpty then Array.replicate ts.size false else sites).set! i true else sites
      scan (i+1) annotation stop sites
    else sites
  termination_by ts.size-i

/-- A value call can select an imported function named `type.size`.
    Only the tested and the inline instruction heads select a type. -/
def layoutOperands (ts : Array Token) (kind : Logical.Layout.RowKind) (read : Nat → Option Nat → Option α) : List α :=
  if kind matches .valueArm then [] else
  let first := (Logical.callMarker? ts kind).elim 0 (·+1)
  if first ≥ ts.size then [] else
  let test := (Logical.Calls.testHead? ts first).bind (fun j => read j none)
  let body := read (Logical.Calls.inlineStart ts first ts.size) (some ts.size)
  test.toList ++ body.toList

def layoutTypes (ts : Array Token) (kind : Logical.Layout.RowKind) :=
  layoutOperands ts kind fun j last? => layoutOperand? ts j last?

def typedCounts (ts : Array Token) (indented : Bool) (header := 0) (kind := Logical.Layout.RowKind.statement) :=
  let counts := Dimension.uses ts
  if header == ts.size || counts.isEmpty then counts else
  let layouts := layoutTypes ts kind
  let direct := fun (c : Dimension.Count) => c.owner < header ||
    layouts.any (fun (a,b) => a ≤ c.owner && c.owner < b)
  if counts.all direct then counts else
  let roles := argumentSites (typeShape ts counts) header indented
  counts.filter fun c => direct c || roles[c.owner]?.getD false

/-- The row may supply both the loop keyword and the separator. -/
private def selectorStart (env : Substitution.Bindings) (ts : Array Token) (j : Nat) :=
  j > 0 && (token env ts[j-1]!).text == "in" && staticHeader ts (token env) (j-1)

/-- Table cells can become declarations or places in an inner selection. -/
private def tableCell (env : Substitution.Bindings) (ts : Array Token) (groups : Nat) : Nat → Bool
  | 0 => false
  | j+1 => match ts[j]!.text with
    | "]" => tableCell env ts (groups+1) j
    | "[" =>
      if groups > 0 then tableCell env ts (groups-1) j
      else selectorStart env ts j
    | "=" | ":=" | "=>" | ";" => false
    | _ => tableCell env ts groups j

/-- Inside an explicit count, a substituted operand supplies its selected value. -/
def lexicalOperand (env : Substitution.Bindings) (ts : Array Token) (i : Nat) (value : String) : Bool := Id.run do
  if catalogOperand env ts i value || (selectorStart env ts i && (Family.Range.dots? ts i).isNone) ||
      tableCell env ts 0 i then return true
  let next := ts[i+1]?
  if next.any (·.text == "(") then return true
  let target := next.any (Parser.applicationStart ts[i]!)
  if target && (Parser.angleEnd ts (i+2) 1).isSome then return true
  let prev := if i < 2 then "" else ts[i-1]!.text
  unless target || (prev matches "<" | "," | "&") do return prev != "[" && inType env ts i
  let typed := inType env ts i
  if typed && prev == "<" then return true
  let stop := Logical.Rows.stop ts i ts.size
  let terminal := fun t =>
    let word := (token env t).text
    if target then word matches "(" | "." else word matches ">" | ">>"
  if !typed && !ts.any terminal (i+1) stop then return false
  let first := i - Logical.Calls.through i (fun j => !boundary ts[i-1-j]!.text) 0
  let row := ts.extract first stop
  let ty := (row.map (token env)).set! (i-first) ts[i]!
  let counts := Dimension.uses ty
  if counts.any (fun c => c.first ≤ i-first && i-first < c.stop) then return false
  if typed then return true
  -- A joined name or computed count can hide a balanced application.
  let shape := (typeShape ty counts).map fun t =>
    if t.text.contains '{' then {t with text := "T"} else t
  let j := i-first
  return (target && (Parser.applicationEnd shape (j+1) ts[i]! shape[j+1]!).isSome) ||
    (prev != "[" && inType env shape j)

/-- A forwarded cell can already carry the place of an earlier row. -/
def placeSite (t : Token) := match t.role with
  | .catalog _ cell _ => cell
  | _ => t.toSite

/-- An expression reads the cell's place with its original index sites. -/
@[inline] def resolveCell (env : Substitution.Bindings) (ts : Array Token) (i : Nat) (t : Token) : Token := Id.run do
  if t.role matches .privateWord _ none then
    if i > 0 && ts[i-1]!.text == "." then return {t with role := .ordinary}
  let .catalog place cell indices := t.role | return t
  if Family.followsQuote t.text || lexicalOperand env ts i place then return t
  let role := if indices.isEmpty then .ordinary else TokenRole.indexed indices
  return {t.atCell cell with text := place, role}

/-- Backticks let a declaration reader keep the literal and a place
    reader take the selected cell. -/
@[inline] def selected (lex : Lexical) (sites : RowSites) (env : Substitution.Bindings) (ts : Array Token)
    (i : Nat) (source value : Token) : Token := Id.run do
  if let .spelling key := value.role then
    if source.text != value.text then
      let chosen := locate sites env source {value with role := .ordinary}
      let quoted := protectedLiteral lex.rows source key
      if quoted && lexicalOperand env ts i value.text then
        let indices := match chosen.role with
          | .indexed ks | .catalog _ _ ks => ks
          | _ => []
        return {source with text := key, role := .catalog chosen.receiverKey.text (placeSite chosen) indices}
      -- An unbound quote keeps a whole catalog or type literal.
      -- Its member suffix takes the same selection as a joined name.
      if quoted && i > 0 && (ts[i-1]!.text matches "." | "::") then
        let wrapped := "{" ++ source.text ++ "}"
        if let some field := env[wrapped]? then
          return locate sites env {source with text := wrapped, role := .ordinary}
            {value with text := field, role := .ordinary}
      return chosen
  return locate sites env source value lex

/-- An ordinary or private spelling with no binding cannot acquire a cell site.
    Ranges and interpolated names can still refer to other keys. -/
@[inline] def unbound (env : Substitution.Bindings) (t : Token) :=
  (t.role matches .ordinary | .spelling _) && !roleMarker t.text && !t.text.contains '{' && !env.contains t.text

/-- A selector reads the enclosing names. The body reads the shadowed
    bindings until the first dedent or closing delimiter. -/
@[inline] def bindings (ts : Array Token) (outer : Substitution.Bindings)
    (live : List Scope) (i : Nat) (t : Token) (sources : Array RowOrigin) : Substitution.Bindings :=
  match live with
  | [] => outer
  | s::_ =>
    if i >= s.body then
      if s.worker?.any (fun worker => worker.types.contains i || interpolated sources t) then s.outer else s.inner
    else if i < s.binder || i >= s.selector then s.outer
    else if i+1 == s.selector then if t.text == "in" then {} else s.outer
    else if ts[i-1]!.text == "{" then {} else s.inner

/-- A contract supplied by a cell retains its lexical module. -/
@[noinline] private def contractToken (lex : Lexical) (env : Substitution.Bindings)
    (ts : Array Token) (i : Nat) (t : Token) :=
  let view := lex.columns env t
  if lex.literal view ts i t then t else
    resolveCell view ts i (selected lex lex.cells view ts i t (token view t lex))

private def inheritedName? (roles : List Token) (label : String) : Option String := do
  guard (!roles.any fun t => t.operandName.unquoted.text == label)
  return if privateName label then label else Surface.spellName (Source.memberName label)

/-- Names written in a worker head bind before selecting a static row.
    A type annotation and an explicit interpolation still see the row. -/
private def workerScope (lex : Lexical) (ts : Array Token) (i : Nat)
    (outer : Substitution.Bindings) (edit : Bool) : Option Scope := do
  let head ← if edit then some i else workerHead? ts i outer
  let contextual := !edit && ts[head+1]?.any (fun t => t.line != ts[head]!.line || t.text == "=>")
  guard (contextual || overlapsWorker ts head outer)
  let (start,column,stop,nested) := workerExtent ts i head
  let row := (ts.extract head stop).push (ts[head]!.toSite.token "<eof>")
  let ⟨roles,annotations,inherits,_⟩ ← if edit then do
    guard (nested && (token outer ts[start]!).text == "edit")
    -- The resident binds inside the edit. Its destinations and failure
    -- branch are selected in the surrounding procedure.
    let exits := (row.findIdx? (fun t => t.text matches "->" | "else")).getD row.size
    let ⟨inputs,types,_,_⟩ := Logical.workerNames (row.extract 0 exits) 1
    some (Logical.WorkerNames.mk inputs (types ++ List.range' exits (stop-head-exits)) false [])
  else Logical.workerHeader? row 0 nested
  let names := roles.filterMap fun t => do
    let name := t.placeKey.text
    guard (shadowsRole outer name && !name.contains '{' && !suppliedName lex.rows t && !lex.free t name)
    -- A role supplied inside a heading can still select its own column.
    if let some row := lex.rows[t.sourceLine-1]? then
      if let .bound _ (some _) (_+1) := row.token t.sourceColumn then
        let home := fun (s : Token) => ((ownerAt? lex.rows s.toSite).bind (·.inputs?)).map (·.definition)
        guard (home ts[head+1]! == home t)
    return name
  let inherited := if !inherits then [] else
    let header := (ts.extract start head) ++ row
    lex.workerRoles <| header.mapIdx fun offset t =>
      let j := start+offset
      if j ≤ head || annotations.contains (j-head) then contractToken lex outer ts j t else t.operandName
  -- A supplied keyword need not supply the signature. A private slot
  -- can hide only columns visible to the worker declaration's author.
  let author := (lex.rows[ts[head]!.line-1]?.bind (·.literal?)).bind (·.inputs?)
  let names := names ++ inherited.flatMap fun (name,slot) =>
    (inheritedName? roles name).elim [] fun spelling =>
      let key? := (author.bind (·.find? spelling)).map (privateSymbol ∘ SuppliedInput.text)
      (spelling :: key?.toList).filter fun key => shadowsRole outer key &&
        (slot == name || author.all (fun a => visible lex.rows lex.headers a.definition key))
  guard (!names.isEmpty)
  let inner := names.foldl (fun (env : Substitution.Bindings) name =>
    let key := "{" ++ name ++ "}"
    let env := env.erase name
    if env.contains key then env else env.insert key (outer.getD name name)) outer
  return ⟨column,head,head,head+1,outer,inner,none,0,some ⟨.ofList (annotations.map (· + head)),names⟩⟩

@[inline] def descend (ts : Array Token) (env : Substitution.Bindings)
    (live : List Scope) (i : Nat) (head : String) (lex : Lexical) : List Scope :=
  if head == "static" && !env.isEmpty then
    (nestedScope ts i env).elim live (· :: live)
  else if (head == ":=" || head == "as" && ts[i-1]?.any (·.text == "]")) && !env.isEmpty then
    (workerScope lex ts i env (head == "as")).elim live (· :: live)
  else live

abbrev InnerRows := Array (Option Substitution.Bindings)

/-- Only a nested selection in a shadowed scope needs an override. -/
@[inline] def remember (scopes : InnerRows) (size i : Nat) (t : Token)
    (stack : List Scope) (env : Substitution.Bindings) :=
  if !stack.isEmpty && t.text == "static" then
    (if scopes.isEmpty then Array.replicate size none else scopes).set! i (some env)
  else scopes

private def selectsInput (entry : LocalKey) (site : String × Nat) (name : String) :=
  ((entry.parameters.lookup 0).getD []).any fun
    | (owner,.selected (some slot)) => owner == site && Family.unbraced slot == name
    | _ => false

/-- An earlier invocation can supply the name of a column. An
    enclosing row of the receiving invocation cannot rename its binder. -/
private def Lexical.headerInput? (lex : Lexical) (scope : Scope) (t : Token) : Option (String × Bool) := do
  let value? := (scope.outer[t.text]?).filter (fun _ => !lex.localColumn t)
  let prior := if value?.isSome then t.text else Family.parameterKey t
  let row ← lex.rows[t.sourceLine-1]?
  let .bound key (some arg) 0 := row.token t.sourceColumn | none
  guard (arg.suppliesName key)
  -- A syntax default can carry a declared input's private name.
  -- Binding that name leaves the constant available to expressions.
  if privateName prior then
    let captured := row.fragment.any fun f => f.keys.fold (init:=false) fun found name input =>
      found || !input.suppliesName name && (row.caller[name]?).map privateSymbol == some prior
    guard (!captured)
  let recipient ← row.statement?
  if Family.bracedName t.text then
    if let some selected := scope.outer[cellKey scope.outer t.text]? then
      if selectsInput arg recipient selected then return (selected,true)
  let site? := match t.role with
    | .composed [(0,m)] =>
      if m.width != t.text.length then none else
        lex.addressSite? scope.outer m t (m.pending? matches some (.via none _))
    | _ => none
  let some (line,name,selected?) := site?.map (fun (line,name,id) => (line,name,scope.outer[slotKey id]?)) <|>
    (lex.headers.find? (·.1.contains prior)).map (fun (_,line) => (line,t.text,value?)) | do
      -- The caller may have filled the hole through a bare column.
      -- Its value cannot name the protected column around that hole.
      guard (Family.inBraces key && Family.inBraces t.text && prior == slotKey t.text)
      return (t.text,false)
  if (lex.rows[line-1]?.bind (·.statement?)) == some recipient then
    if name == Family.parameterKey t then return (t.text,false)
    let bare := Family.unbraced name
    -- Repeating the same input rebinds its column. Another column
    -- can instead have filled the open argument supplied to this one.
    if name.front == '{' then
      let earlier := (lex.supplied.lookup line).bind (·.lookup name)
      unless earlier.any (fun input => Family.roleKey input == Family.roleKey key) do
        return (name,false)
      -- The bare input already named an outer column. Keep its protected
      -- spelling distinct when a second header names that input’s hole.
      if key.front == '{' && name != bare &&
          earlier == some (Family.unbraced key) &&
          lex.earlierColumn row (Family.unbraced key) line bare then
        return (name,false)
    -- A plain input keeps its first supplied alias. A quoted input
    -- can bind a fresh bare column with the same rendered text.
    return (bare,key.front != '{' && name.front != '{' && (key.front == '`' || bare != t.text))
  if ((arg.modules.lookup 0).bind (·.inputs?)).any
      (fun source => !visible lex.rows lex.headers source.definition prior) then
    return (t.text,false)
  let value ← selected?
  guard (value != t.text)
  -- A matching name in the caller alone cannot rename a private column.
  let supplied := row.caller.contains key
  guard (!arg.declared || supplied || site?.isSome)
  -- Two inputs can share a quoted name. In a new header, reuse
  -- the name the first input received before it selected a value.
  if supplied && t.text.front == '`' then
    let alias := Family.roleKey t.text
    if key != alias && row.caller[alias]? == some t.text then
      let m : LocalMark := {width := t.text.length, pending? := some (.via none [(recipient,alias)])}
      if let some (_,issued,_) := lex.addressSite? scope.outer m t then
        return (issued,key.front != '{')
  return (value,key.front != '{' && supplied)

@[inline] def Lexical.declaration (lex : Lexical) (live : List Scope) (env : Substitution.Bindings)
    (ts : Array Token) (i : Nat) (t : Token) (role : TokenRole) (bound : Token) := Id.run do
  let s::_ := live | return bound
  unless s.binder ≤ i && i+1 < s.selector do return bound
  if (role matches .catalog ..) || lex.literal env ts i t then return bound
  let some (text,bare) := lex.headerInput? s t |
    return if Family.inBraces t.text && lex.unsupplied t t.text then t else bound
  if bare then return {t with text,role := .ordinary}
  if text == t.text then return t
  return {t with text,role := .composed [(0,{width := text.length,spelling? := some text})]}

/-- A worker can hide a column named by a default. Only a whole hole
    for that worker role can follow the default back to its earlier input. -/
def Lexical.workerColumn (lex : Lexical) (live : List Scope) (env : Substitution.Bindings)
    (ts : Array Token) (i : Nat) (t : Token) (role : TokenRole) (bound : Token) : Token := Id.run do
  let .composed [(0,m)] := role | return bound
  let s::_ := live | return bound
  unless i ≥ s.body && s.worker?.any (fun w => !w.types.contains i && w.names.contains t.text) do return bound
  let requested := cellKey env (firstKey env t lex)
  if lex.before t requested || lex.foreign t requested ||
      memberSite lex.rows env ts i || lexicalOperand env ts i t.text then return bound
  let some (.via id uses) := m.pending? | return bound
  let column := if s.outer.contains t.text then t.text else slotKey t.text
  let some (_,line) := lex.headers.find? (·.1.contains column) | return bound
  let some formal := (lex.supplied.lookup line).bind (·.lookup column) | return bound
  let some header := lex.rows[line-1]? | return bound
  let some site := header.statement? | return bound
  let some input := uses.lookup site | return bound
  unless m.width == t.text.length && Family.unbraced input == t.text do return bound
  unless (header.fragment.bind (·.keys[formal]?)).any (selectsInput · site t.text) do return bound
  let parts := [(0,{m with pending? := some (.via id ((site,formal)::uses))})]
  let issued := {t with role := .composed parts}
  return resolveCell env ts i (selected lex lex.cells env ts i issued (composed env issued parts lex))

/-- Bind in source order and retain the scope of each nested selection. -/
def walk (ts : Array Token) (outer : Substitution.Bindings) (i : Nat)
    (stack : List Scope) (out : Array Token) (sites : RowSites := none) (lex : Lexical := {})
    (scopes : InnerRows := #[]) : Array Token × InnerRows :=
  if h : i < ts.size then
    let t := ts[i]
    let live := if stack.isEmpty then [] else active ts i t stack
    let sources := lex.rows
    let env := bindings ts outer live i t sources
    let skip := unbound env t
    let view := if skip then env else lex.columns env t
    let plain := skip || lex.literal view ts i t
    let value := if plain then t else token view t lex
    let next := descend ts env live i value.text lex
    let place := if plain then t else selected lex sites view ts i t value
    let bound := if plain then t else resolveCell view ts i place
    let emitted := lex.declaration live view ts i t place.role bound
    let emitted := lex.workerColumn live view ts i t place.role emitted
    walk ts outer (i+1) next (out.push emitted) sites lex (remember scopes ts.size i emitted stack env)
  else (out,scopes)
termination_by ts.size-i

/-- An outer selection and the private alias of its cell. A fallback
    spelling only supplies operands selected before the nested body. -/
structure PriorColumn where
  line : Nat
  symbol : String
  formal? : Option String
  parameterOnly : Bool

/-- A nested selector reads the current row. Its body still has the
    authored operands, including any formal bound by a later worker. -/
structure Context where
  template : Array Token
  env : Substitution.Bindings
  scopes : InnerRows
  fallback : List String
  lexical : Lexical
  /-- Shadowed cell, header line, private symbol and the input, if any,
      used to declare the nested column. -/
  reused : List (String × PriorColumn) := []

private structure SelectedWorker where
  begin_ : Nat
  end_ : Nat
  line : Nat
  author : RowOrigin
  slots : Thunk (Std.HashMap String String)
  written : Thunk (Std.HashSet String)

private def workerSelection? (tables : Family.Scope) (ts : Array Token) (i : Nat) : Option SelectedWorker := do
  let head ← workerHead? ts i {}
  let author ← tables.sites[ts[head]!.line-1]?
  guard (!author.caller.isEmpty)
  let (start,column,stop,nested) := workerExtent ts i head
  let row := (ts.extract head stop).push (ts[head]!.toSite.token "<eof>")
  -- Only an authored pending read can require the selected contract.
  let slots := Thunk.mk fun _ => Id.run do
    unless Logical.Layout.Line.headerBody row 1 nested do return {}
    let labels := tables.workerRoles ((ts.extract start head) ++ row)
    return labels.foldl (init := ({} : Std.HashMap String String)) fun slots (label,slot) =>
      slots.insert (if privateName label then label else Surface.spellName (Source.memberName label)) slot
  let body := (row.findIdx? (·.text == "=>")).elim stop fun j => head+j+1
  let end_ := if nested then Logical.Rows.indented ts column stop else stop
  let written := Thunk.mk fun _ => Std.HashSet.ofList
    ((Logical.workerNames row 1).roles.map fun t => t.operandName.unquoted.text)
  return ⟨body,end_,ts[head]!.line,author,slots,written⟩

private def SelectedWorker.lookup (w : SelectedWorker) (i : Nat) (ref : WorkerSource) : Option (String × WorkerRead) := do
  guard (i >= w.begin_ && ref.statement? == w.author.statement? &&
    ref.instance? == w.author.instance? && ref.file? == w.author.file)
  return (← w.slots.get[ref.key]?,⟨w.line,ref.alias?⟩)

abbrev WorkerEdits := Std.HashMap Nat (Option (String × String × WorkerRead))

/-- A contract chosen by a static cell is known only inside that copy.
    Earlier lexical roles continue to govern its selector. -/
private def workerEdits (pending : Option Context) (tables : Family.Scope) (tokens : Array Token) : WorkerEdits := Id.run do
  let mut edits := {}
  if tables.sites.isEmpty || !tokens.any (·.text == "fn") then return edits
  let mut live := []
  let mut nested := 0
  for i in [:tokens.size] do
    let t := tokens[i]!
    live := live.dropWhile fun (w : SelectedWorker) => i >= w.end_
    if i >= nested then
      if t.text == "static" && tokens[i+1]?.any (fun a => a.text matches "for" | "expand") then
        nested := Logical.Rows.indented tokens t.column (Logical.Rows.stop tokens i tokens.size)
      else if t.text == ":=" then
        if let some w := workerSelection? tables tokens i then live := w :: live
    if live.isEmpty || t.isDelimiter || t.text == ";" then continue
    -- An earlier selection may already have moved the operand to a cell.
    let t := (pending.bind (·.template[i]?)).getD t
    let some row := tables.sites[t.sourceLine-1]? | continue
    unless row.fragment.isSome do continue
    let refs := (row.token t.sourceColumn).workers row t.sourceColumn
    if refs.isEmpty then continue
    let found := live.findSome? fun w => refs.findSome? fun ref => do
      let pair ← w.lookup i ref
      -- Continue to the worker that bound this fragment's own role.
      guard (pair.1 != Source.memberName ref.key || !w.written.get.contains pair.1)
      return (ref,pair)
    let some (ref,slot) := found | continue
    edits := edits.insert i (if ref.offset == 0 then some (ref.key,slot) else none)
  return edits

def WorkerEdits.order (edits : WorkerEdits) (size : Nat) :=
  (Array.ofFn (fun i : Fin size => i)).filter fun i => edits[i.val]? != some none

def WorkerEdits.word (edits : WorkerEdits) (i : Nat) (t : Token) :=
  match edits[i]? with
  | some (some (key,slot,read)) =>
    let text := if transferWord t.text then t.text else if transferWord key then "`" ++ key ++ "`" else key
    {t with text,role := .privateWord slot (some read)}
  | _ => t

/-- One supplied expression can yield several tokens. Retain its first
    site for the worker's role and apply the same order to pending rows. -/
def WorkerEdits.apply (edits : WorkerEdits) (pending : Option Context) (ts : Array Token) :=
  if edits.isEmpty || ts.isEmpty then (pending,ts) else
  let order := edits.order (ts.size-1)
  let bound := order.map fun i => edits.word i.val ts[i.val]!
  let next := pending.map fun p =>
    {p with template := order.map fun i => edits.word i.val p.template[i.val]!,
            scopes := if order.size+1 == ts.size then p.scopes else order.filterMap fun i => p.scopes[i.val]?}
  (next,bound.push ts.back!)

def rebind (pending : Option Context) (tables : Family.Scope) (tokens : Array Token) :=
  (workerEdits pending tables tokens).apply pending tokens

abbrev Context.sites (p : Context) := p.lexical.cells

/-- A worker leaves a braced fallback for each hidden bare column.
    A nearer bare binder takes precedence over that fallback only. -/
def Context.inside (c : Context) (i : Nat) :=
  let selected := c.scopes[i]?.join
  let fallback := selected.elim c.fallback fun hidden =>
    hidden.fold (init:=c.fallback) fun names key _ =>
      if key.front == '{' && !c.env.contains key then key :: names else names
  {c with env := selected.getD c.env, fallback}

/-- A compound name can select a generated column. A single hole
    selects the cell itself, even if it spells a later binder. -/
private def assembled (t : Token) : Bool :=
  match t.role with
  | .composed [(0,m)] => m.width < t.text.length
  | .composed _ => true
  | _ => t.text.contains '{' && !Family.bracedName t.text

/-- Earlier selections keep their addresses. The width separates the
    written root from any suffix supplied by an interpolation. -/
def delayedSymbol (address : String) (key : String) :=
  let name := Source.memberName key
  address ++ toString name.length ++ (if key.front == '`' then "Q" else "N") ++ name

/-- Test a fixed or selected private slot of this invocation. -/
@[inline] private def privateSlot (row : RowOrigin) (key : String) (used : String → Bool)
    (declared := false) :=
  (row.caller[key]?).any (fun slot => slot.startsWith privateStem && (declared || used (privateSymbol slot))) ||
  row.privateRoots.selected?.any (fun plan => used (delayedSymbol plan.address key))

/-- A worker keeps its own bare input name in the selector. Match an
    explicit hole only against that invocation's address. -/
@[inline] def Context.innerHole? (p : Context) (first i : Nat) (names : Array String)
    (origins : Array RowOrigin) (inputs : List (String × String)) (t : Token) : Option String := do
  let .composed [(0,m)] := t.role | none
  let key ← m.spelling?
  guard (m.width == t.text.length && names.contains key)
  let header ← origins[p.template[first-1]!.sourceLine-1]?
  -- A supplied operand can have the spelling of a private column.
  -- Its private address survives until the protected slot itself opens.
  if let some input := (inputs.lookup key).filter (· != key) then
    if (header.fragment.bind (·.keys[key]?)).any (·.declared) then
      let outer := slotKey key
      guard (p.env.contains outer && !p.lexical.unsupplied t outer || staticHeader p.template id (first+i))
    else
      -- A second input can issue the first input's name as a
      -- column. It cannot reopen that input's hole.
      guard (Family.roleKey input == Family.roleKey key)
  guard (header.caller[key]? == some t.text || privateSlot header key (· == t.text))
  if let some peer := inputs.lookup key then
    guard (peer == key || header.caller[peer]? != some t.text)
  guard ((explicitKey? p.env t).all p.fallback.contains)
  let active := fun k => p.env.contains k || privateSlot header k (fun slot => overlaps p.env ("{" ++ slot ++ "}"))
  guard (p.env.contains t.text || hasColumn active key)
  return "{" ++ key ++ "}"

/-- An unrelated selection may supply the keywords of a later header.
    Its cells cannot settle a hole in that header or its body. -/
private def selectsHead (row : RowOrigin) (names : Array String) (fallback : String) :=
  row.privateRoots.selected?.any fun plan =>
    let target := Family.roleKey fallback
    plan.commands.any fun k =>
      Family.roleKey k != target && (names.contains k || privateSlot row k names.contains)

/-- Keep the scope of an input already supplied by name. A bare column
    takes priority over a protected fallback unless the earlier spelling
    names another column or a private input of the same row. -/
private def Context.openColumn (p : Context) (first : Nat) (names : Array String)
    (origins : Array RowOrigin) (t : Token) : Bool := Id.run do
  let key := firstKey p.env t
  -- Keep a rewrapped hole open for the same inner column
  -- whether it stands alone or forms part of a longer name.
  if p.env.contains key || assembled t || key.startsWith "{{" then return true
  if Family.inBraces t.text && names.contains (slotKey t.text) then return true
  unless key.front == '{' do return false
  let fallback := cellKey p.env key
  let some value := p.env[fallback]? | return false
  let header := origins[p.template[first-1]!.sourceLine-1]?
  if let .composed [(0,m)] := t.role then
    let declares := fun k => names.contains k ||
      header.any (fun row => privateSlot row k (hasColumn names.contains))
    if m.spelling? == some (Family.unbraced t.text) && !hasColumn declares fallback then return true
  if header.any (selectsHead · names fallback) then return true
  let name := Family.unbraced key
  if fallback.front == '`' && names.contains name && !hasColumn names.contains value then
    let used := fun slot => p.env.contains slot || names.contains slot
    let bound := header.any fun row =>
      row.caller[fallback]? == some name || hasColumn (fun k => privateSlot row k used true) name
    unless bound do return true
  return (header.bind (·.statement?)).isNone &&
    ((ownerAt? origins t.toSite).bind (·.inputs?)).isNone

/-- A private column can come from a delayed selection without a
    replacement at the original site of the operand. -/
private def selectedHole (origins : Array RowOrigin) (names : Array String) (t : Token) :=
  Family.inBraces t.text && ((ownerAt? origins t.toSite).bind (·.inputs?)).any fun (owner : StatementInputs) =>
    owner.address?.any fun addr => names.contains (delayedSymbol addr (Family.unbraced t.text))

private def Lexical.inputSlot? (lex : Lexical) (arg : Token) : Option String := do
  let row ← lex.rows[arg.sourceLine-1]?
  let .bound key _ 0 := row.token arg.sourceColumn | none
  guard (key.front == '{')
  return key

/-- Match each column to the input that declared it. Fields inside a
    supplied tuple have separate addresses at their operand offsets. -/
def inputSlots (rows : Array RowOrigin) (ts : Array Token) (i : Nat)
    (names : Array String) (written : Array Token) : List (String × String) := Id.run do
  unless (rows[ts[i]!.sourceLine-1]?).any (·.statement?.isSome) do return []
  let last := (Family.loopSeparator? ts (i+2) (fun _ => false)).getD (i+3)
  let mut slots := []
  for j in [i+2:last] do
    let source := ts[j]!
    let some row := rows[source.sourceLine-1]? | continue
    let .bound input _ offset := row.token source.sourceColumn | continue
    let t := written[j]!
    let t := if t.text == "{" then {t with text := "{" ++ written[j+1]!.text ++ "}"} else t
    let name := ((Family.wholeHole? t).filter names.contains).getD t.placeKey.text
    if names.contains name then
      let field := if offset == 0 then input else slotId offset input
      slots := (name,field) :: slots
  return slots

/-- A declaration can hide the quoted spelling of its input or of the selected name. -/
private def quotedAlias? (row : Option RowOrigin) (names : Array String) (formal : String) (key := formal) : Option String := do
  let raw ← row.bind (fun r => r.caller[formal]?)
  guard (raw.front == '`' && !names.contains raw)
  let role := Family.roleKey raw
  guard (role == formal || role == key)
  return raw

/-- Save the choice a new binder would hide. An explicit use of the
    formal that supplies this binder still reads the new row. -/
private def Context.hidden (p : Context) (i : Nat) (names : Array String)
    (inputs : List (String × String)) : List (String × PriorColumn) :=
  let header := p.lexical.rows[p.template[i]!.sourceLine-1]?
  let statement := header.any (·.statement?.isSome)
  let quotes := if inputs.isEmpty then [] else names.foldl (init := []) fun acc key => Id.run do
    let some formal := inputs.lookup key | return acc
    let some raw := quotedAlias? header names formal key | return acc
    return (raw,formal) :: acc
  let names := quotes.foldl (fun names col => names.push col.1) names
  let selected := fun name =>
    let key := cellKey p.env name
    if !Family.inBraces name || (inputs.lookup name).isNone then key else
      let column := {p.template[i]! with text := name, role := TokenRole.ordinary}
      let slot := cellKey (p.lexical.columns p.env column) name
      if p.env.contains slot then slot else key
  -- A binder may hide a different spelling of its role. Save each
  -- physical key once, with its original site and brace distinction.
  let keys := if !statement then names else Analysis.withMembers names.size names.toList fun contains =>
    p.lexical.headers.foldl (fun keys (outer,_) =>
      outer.foldl (fun keys k =>
        if !contains k && hasColumn contains k && !keys.any (fun name => selected name == k)
        then keys.push k else keys) keys) names
  Analysis.Indexed.foldlArray keys [] fun kept j name => Id.run do
    let key := selected name
    let some value := p.env[key]? | return kept
    let some line := columnLine? key p.lexical.headers | return kept
    let own : Bool := j < names.size
    let formal := if own then inputs.lookup name <|> quotes.lookup name else none
    if value == key && formal.isNone then return kept
    let parameterOnly := !own || !(name.front == '{' || privateName name || formal.isSome)
    if parameterOnly && !statement then return kept
    return (key,⟨line,slotId line key,formal,parameterOnly⟩) :: kept

/-- The same source column supplies an address's value and lexical site. -/
def bindSlots (env : Substitution.Bindings) (sites : RowSites) (slots : List (String × String)) :=
  if slots.isEmpty then (env,sites) else
    let bound := slots.foldr (fun (slot,key) acc => acc.insert slot env[key]!) env
    let cells := sites.map fun read k => read ((slots.lookup k).getD k)
    (bound,cells)

/-- Save both the value and its site before the nested columns take effect. -/
def Context.enter (c : Context) (i : Nat) (names : Array String) (inputs : List (String × String)) :=
  let p := c.inside i
  let reused := p.hidden i names inputs
  let aliases := reused.filterMap fun (key,col) =>
    let id := slotKey col.symbol
    if p.env.contains id then none else some (id,key)
  let (env,cells) := bindSlots p.env p.sites aliases
  {p with env,reused,lexical := {p.lexical with cells}}

/-- An operand inserted into a later directive can still name that
    directive's own binder. Keep its formal until the row is selected. -/
private def Context.reserved (p : Context) (first size : Nat) : Array (List Scope) := Id.run do
  if p.reused.all (·.2.parameterOnly) then return #[]
  let mut stack := []
  let mut scopes := Array.mkEmpty size
  for i in [first:first+size] do
    let t := p.template[i]!
    stack := active p.template i t stack
    scopes := scopes.push stack
    if t.text == "static" then
      stack := (nestedScope p.template i p.env).elim stack (· :: stack)
  return scopes

/-- Mark an earlier selection at its written position. Leaving the
    original text intact keeps other parts available to later binders. -/
def Context.carried? (p : Context) (header t : Token) (scopes : List Scope) : Option Token := do
  guard (!p.reused.isEmpty)
  let lex := p.lexical
  let env := lex.columns p.env t
  let receiver := lex.rows[header.sourceLine-1]?
  let recipient := receiver.bind (·.statement?)
  let marks := match t.role with | .composed ms => ms | _ => []
  let earlier := lex.precedes t recipient
  let carry := fun (out : LocalMarks) i width key (unfilled : Bool) => Id.run do
    let arg := if i == 0 then t else component t i
    let earlier := if i == 0 then earlier else lex.precedes arg recipient
    -- A written hole requests the first available column. Once bound,
    -- its mark names that cell through any subsequent shadowing.
    let key := if unfilled then cellKey env key else key
    if earlier then
      if let some m := marks.lookup i then
        if let some (.via _ uses) := m.pending? then
          if recipient.any (fun site => p.reused.any fun (_,col) =>
              col.formal?.any fun f => uses.contains (site,f)) then return (i,m) :: out
    if let some site := recipient.filter (fun _ => !earlier) then
      if let some m := marks.lookup i then
        if (lex.address? env m arg).isSome then return (i,m) :: out
      let uses := (lex.rows[arg.sourceLine-1]?).elim [] fun row =>
        let source := row.token arg.sourceColumn
        let prior := source.supplies row
        if row.statement? == some site then
          if let .bound slot _ 0 := source then (site,slot) :: prior else prior
        else prior
      let declares := fun formal => uses.any fun (owner,input) => owner == site &&
        (input == formal || input.front == '{' && Family.unbraced input == formal &&
          !receiver.any (fun row => row.caller.contains input))
      if p.reused.any (fun (_,col) => col.formal?.any declares) then return out
    let some ⟨line,symbol,formal?,parameterOnly⟩ := p.reused.lookup key | return out
    if earlier && recipient.any (fun site => formal?.any (lex.namesInput arg site)) then
      return (i,{width,spelling? := some (slotId header.sourceLine key)}) :: out
    if parameterOnly && !earlier then return out
    -- Saving a hidden column cannot grant a component access to its binding.
    if !unfilled && lex.excludes t i ((t.text.drop i).take width) key then return out
    let kept := (i,{width,spelling? := some symbol}) :: out
    -- A private input may have been declared in this same statement.
    if earlier && privateName key then return kept
    let issuer := (lex.rows[line-1]?).bind (·.statement?)
    if !unfilled && lex.precedes arg issuer then
      return if lex.namesColumn arg line key then kept else out
    let here := (lex.rows[arg.sourceLine-1]?).bind (·.statement?)
    if let some use := (lex.inputSlot? arg).filter (fun _ => !earlier) then
      if here == recipient && formal? == some use then return out
      if scopes.any (fun scope => (p.template.extract scope.binder (scope.selector-1)).any fun binder =>
          here == (lex.rows[binder.sourceLine-1]?.bind (·.statement?)) && lex.inputSlot? binder == some use) then return out
    if let some formal := formal?.filter (fun _ => !earlier) then
      if let some m := marks.lookup i then
        if let some (.syntaxInput site) := m.pending? then
          if recipient == some site && m.spelling? == some (Family.unbraced formal) then return out
    let author := ((ownerAt? lex.rows arg.toSite).bind (·.inputs?)).map (·.definition)
    if issuer == recipient || author == recipient || author.any (fun id => !visible lex.rows lex.headers id key) then return out
    return kept
  let marked := marks.foldl (init := []) fun out (i,m) =>
    let key := (t.text.drop i).take m.width
    let request := choice lex env t i m key
    carry out i m.width (cellKey env request) false
  let input := if !assembled t then
      let key := firstKey env t lex
      let slot := cellKey env key
      let supplied := marks.isEmpty && ((p.reused.lookup slot).bind (·.formal?)).isSome
      if earlier || supplied then carry [] 0 t.text.length slot false
      else []
    else []
  let picked := if !input.isEmpty then input else foldHoles t (fun out i key =>
    if (marks.lookup i).isSome then out else carry out i key.length key true) marked
  guard (!picked.isEmpty)
  let remaining := marks.filter (fun (i,_) => (picked.lookup i).isNone)
  return {t with role := .composed ((picked ++ remaining).mergeSort fun a b => a.1 ≤ b.1)}

/-- A helper can supply a complete worker name through an outer column.
    Keep the recipient's bare operand and whole value hole distinct. -/
private def Context.completedInput? (p : Context) (recipient : Option (String × Nat)) (names : Array String)
    (source supplied : Token) : Option (String × Option LocalMark) := do
  let .composed [(0,m)] := source.role | none
  guard (m.width == source.text.length && Family.bracedName source.text)
  let some (.via _ uses) := m.pending? | none
  let input ← uses.lookup (← recipient)
  let value ← p.env[cellKey p.env source.text]?
  guard (value != source.text && !p.lexical.precedes source recipient)
  if input == value && supplied.text == value then return (value,none)
  guard (input == slotKey value && names.contains value)
  return (value,some {m with width := value.length})

/-- Keep an explicitly selected outer value when a worker shadows its
    column, and any completed name bound here. Read the other operands
    with all active columns visible. -/
def Context.body (p : Context) (first : Nat) (written : Array Token) (names : Array String)
    (origins : Array RowOrigin) (inputs : List (String × String)) :=
  let held := p.reserved first written.size
  let recipient := origins[p.template[first-1]!.sourceLine-1]?.bind (·.statement?)
  let read := fun i (supplied : Token) =>
    let source := p.template[first+i]!
    if let some kept := p.carried? p.template[first-1]! source (held[i]?.getD []) then kept
    else if let some key := p.innerHole? first i names origins inputs source then
      {source with text := key, role := .ordinary}
    else if let some (text,mark) := p.completedInput? recipient names source supplied then
      {source with text,role := mark.elim .ordinary (fun m => .composed [(0,m)])}
    else if supplied.text != source.text && !p.lexical.precedes source recipient &&
        (((interpolated origins source || selectedHole origins names source) &&
          !p.openColumn first names origins source) ||
         (assembled source && names.contains supplied.text)) then supplied else source
  written.foldl (init := Array.mkEmpty written.size) fun out t => out.push (read out.size t)

def columns (parent : Option Context) (f : Family) (row : Array String × Nat) (width : Nat := 0) : Substitution.Bindings × RowSites :=
  match parent with
  | none =>
    let env := Substitution.environment f.names row.1
    (env,f.origins row.2 env)
  | some p =>
    let sites := f.nestedSites row.2 p.sites width
    let env := p.fallback.foldl (fun env key =>
      if f.names.contains (Family.unbraced key) then env.erase key else env) p.env
    (Substitution.addColumns env f.names row.1,sites)

def lexical (parent : Option Context) (tables : Family.Scope) (names : Array String) (line : Nat)
    (own : List (String × String) := []) : Lexical :=
  let headers := if tables.sites.isEmpty then [] else (names,line) :: parent.elim [] (·.lexical.headers)
  let earlier := parent.elim [] (·.lexical.supplied)
  let supplied := if own.isEmpty then earlier else (line,own) :: earlier
  {rows := tables.sites,headers,supplied,workerRoles := tables.workerRoles}

/-- Exact binders win. A quoted declaration cannot use the bare fallback. -/
@[inline] private def alias? (aliases : Substitution.Bindings) (key : String)
    (literal : String → Bool := fun _ => false) :=
  aliases[key]? <|> (aliases[Source.memberName key]?).filter fun _ => !literal key

def localToken (read : Nat → Option String → Option (RowOrigin × Substitution.Bindings))
    (member : String → Bool) (t : Token) : Token :=
  let first := read 0 none
  let aliases := first.elim {} (·.2)
  if let .spelling raw := t.role then
    match alias? aliases raw with
    | some key => {t with text := key}
    | none => if aliases.contains ("`" ++ raw ++ "`") then {t with text := raw, role := .ordinary} else t
  -- A generated word can spell a different, literal declaration.
  else if let some key := if (t.role matches .composed _) || assembled t then none else alias? aliases t.text member then
    {t with role := .privateWord key}
  else
    let at_ := fun i => if i == 0 then first else read i none
    let parts : LocalMarks := if !t.text.contains '{' then [] else
      foldHoles t (fun parts i key =>
        let name := Family.unbraced key
        if (at_ i).any (fun a => (Substitution.interpolation a.2 name).isSome) then
          (i,⟨key.length,some name,none⟩) :: parts
        else parts) []
    let marks : LocalMarks := match t.role with
      | .composed existing => if parts.isEmpty then existing else
        (existing ++ parts.filter fun (p : Nat × LocalMark) => (existing.lookup p.1).isNone).mergeSort fun a b => a.1 ≤ b.1
      | _ => parts.reverse
    if marks.isEmpty then t else
      let choose : Nat → LocalMark → String → Option (String × String) := fun offset mark key => do
        if let some (.delayed addr name) := mark.pending? then
          if let some slot := (read offset (some addr)).bind (fun a => a.2[name]?) then return (slot,name)
        let (header,aliases) ← at_ offset
        let raw := if privateName key then mark.spelling?.getD key else Family.unbraced key
        let slot ← if privateName key || Family.inBraces key then
            Substitution.interpolation aliases raw
          else alias? aliases raw
        if Family.inBraces key && !aliases.contains raw then
          let quoted := "`" ++ raw ++ "`"
          if header.fragment.any (·.exactInput quoted) then return (slot,quoted)
        return (slot,raw)
      if let some mark := (marks.lookup 0).filter (·.width == t.text.length) then
        match choose 0 mark t.text with
        | none => t
        | some (slot,key) => {t with text := slot, role := .composed [(0,⟨slot.length,some key,none⟩)]}
      else
        let remap := fun (part : Nat × LocalMark) =>
          let key := (t.text.drop part.1).take part.2.width
          match choose part.1 part.2 key with
          | none => part
          | some (symbol,_) => if symbol == key then part else (part.1, {part.2 with spelling? := some symbol,pending? := none})
        let parts := marks.map remap
        let size := marks.head?.elim 0 (·.1)
        let root := t.text.take size
        let parts := if let some slot := (aliases[root]?).filter (fun _ => !member root) then
            (0,⟨size,some slot,none⟩) :: parts
          else parts
        {t with role := .composed parts}

def delayed? (header : RowOrigin) (outer : Substitution.Bindings) : Option Substitution.Bindings := Id.run do
  let some select := header.privateRoots.selected? | return none
  let some scope := header.fragment | return none
  let args := select.commands.foldl (init := none) fun (env : Option Substitution.Bindings) key =>
    let bind := fun value => some ((env.getD header.caller).insert key value)
    match header.caller[key]? with
    | none => (outer[delayedSymbol select.address key]?).elim env bind
    | some name =>
      let name := callerColumn header key name
      let supplied : Option String := do
        let input ← scope.keys[key]?
        let site ← input.modules.lookup 0
        let address ← (← site.inputs?).address?
        outer[delayedSymbol address (Family.unbraced name)]?
      let value := supplied.getD (bindName outer name)
      if value == name then env else bind value
  let some args := args | return none
  let picked := select.names args
  let slot := fun key => (header.caller[key]?).filter fun name =>
    name.startsWith privateStem && (scope.keys.find? key).any (·.declared)
  let (aliases,changed) := picked.foldl (init := (({} : Substitution.Bindings),false)) fun (names,changed) key =>
    if let some name := slot key then
      let bare := Source.memberName key
      (names.insert key (privateSymbol name),changed || bare != key && !picked.contains bare && (slot bare).isSome)
    else (names.insert key (delayedSymbol select.address key),true)
  unless changed do return none
  return some aliases

structure Targets where
  words : Std.HashSet String := {}
  owners : Std.HashMap String (Option (RowOrigin × Substitution.Bindings)) := {}

def pendingNames (lex : Lexical) (env : Substitution.Bindings) (ts : Array Token) : Targets := Id.run do
  let some (keys,_) := lex.headers.head? | return {}
  -- Every grammatical head consists of lowercase letters. A protected
  -- input or an interpolation can still supply a piece of that word.
  let piece := fun (s : String) => s.toSubstring.all Char.isLower || s.front == '`' || s.contains '{'
  unless keys.any (fun k => (env[k]?).any piece) do return {}
  let mut words : Std.HashSet String := {}
  let mut owners : Std.HashMap String (Option (RowOrigin × Substitution.Bindings)) := {}
  let mut line := 0
  for t in ts do
    if t.sourceLine != line then
      line := t.sourceLine
      let some row := lex.rows[line-1]? | continue
      let some plan := row.privateRoots.selected? | continue
      if owners.contains plan.address then continue
      let pending := delayed? row env
      owners := owners.insert plan.address (pending.map (row, ·))
      if let some aliases := pending then
        words := aliases.fold (init:=words) fun acc key _ => acc.insert (Source.memberName key)
  return ⟨words,owners⟩

/-- Resolve each component at its earlier binder or supplying invocation. -/
private def Targets.lookup (index : Targets) (lex : Lexical) (t : Token) (i : Nat)
    (pending : Option String) : Option (RowOrigin × Substitution.Bindings) := do
  let address ← pending <|> do
    let part := if i == 0 then t else component t i
    let provider ← (ownerAt? lex.rows part.toSite).bind (·.inputs?)
    provider.address?
  let (header,aliases) ← index.owners.getD address none
  let shared := Family.inBraces t.text && lex.headers.any fun (columns,k) =>
    columns.contains (Family.unbraced t.text) && lex.rows[k-1]?.any (·.statement? == header.statement?)
  guard (!shared)
  return (header,aliases)

def rename (lex : Lexical) (index : Targets) (env : Substitution.Bindings) (ts : Array Token) (i : Nat) (t : Token) :=
  let raw := if let .spelling key := t.role then key else t.text
  if !t.text.contains '{' && !(t.role matches .composed _) && !index.words.contains (Source.memberName raw) then t else
    let member := fun key =>
      literal lex.rows env ts i {t with text := key,role := .ordinary} ||
      protectedLiteral lex.rows t key && lexicalOperand env ts i key &&
        !(i > 0 && Template.adjacent ts (i-1) && Template.namePart placeName ts[i-1]!)
    localToken (index.lookup lex t) member t

/-- Keep each issued input accessible when a later declaration has
    the same printed name. The selected value and its site travel together. -/
def Lexical.assigned (lex : Lexical) (env : Substitution.Bindings) (sites : RowSites) : Substitution.Bindings × RowSites := Id.run do
  let some (names,line) := lex.headers.head? | return (env,sites)
  let some (head,slots) := lex.supplied.head? | return (env,sites)
  let slots := if head == line then slots else []
  -- A protected literal can fill an earlier input. Issue its written
  -- name so a joined operand keeps the same address as a whole hole.
  let slots := names.foldl (fun slots name =>
    if name.front == '{' && !(slots.lookup name).isSome then (name,name) :: slots else slots) slots
  if slots.isEmpty then return (env,sites)
  -- A private column can select its own spelling. A catalog still
  -- reads the written name, while a place read needs the private slot.
  let own := slots.filter fun (key,formal) =>
    privateName key && env[key]? == some key &&
      lex.rows[line-1]?.any (fun row => row.fragment.any fun f => (f.keys[formal]?).any (·.declared))
  let env := own.foldl (fun acc (key,formal) => acc.insert key formal) env
  let sites := if own.isEmpty then sites else sites.map fun read key => do
    let cell ← read key
    return if (own.lookup key).isSome then {cell with role := .privateWord key} else cell
  let aliases := slots.flatMap fun (key,formal) => Id.run do
    unless env.contains key do return []
    let issued := [(slotKey (slotId line key),key)]
    let some raw := quotedAlias? lex.rows[line-1]? names formal | return issued
    -- Keep a selected quote available to earlier operands. Its hole
    -- can follow the new input unless a row declares that hole too.
    let column := fun k => env.contains k && (columnLine? k lex.headers).isSome
    let alias := if column raw then slotKey raw else raw
    return if column alias then issued else (alias,key) :: issued
  return bindSlots env sites aliases

private def Lexical.priorInput? (lex : Lexical) (env : Substitution.Bindings)
    (t : Token) (width : Nat) (marked := 0) : Option LocalMark := do
  let row ← lex.rows[t.sourceLine-1]?
  let source := operand row t
  let uses := source.supplies row
  let m : LocalMark := {width,pending? := some (.via none uses)}
  let (line,_,id) ← lex.addressSite? env m t true
  -- Within one invocation the addressed input takes precedence
  -- over its default's supplier, even if the supplier binds later.
  if line ≤ marked then
    let site ← lex.rows[line-1]?.bind (·.statement?)
    guard (lex.rows[marked-1]?.bind (·.statement?) == some site)
  return {m with spelling? := some id}

/-- A supplied input can name a new column even after its original
    interpolation has selected a value. -/
private def Lexical.wordInput? (lex : Lexical) (env : Substitution.Bindings)
    (t : Token) : Option LocalMark := do
  match t.role with
  | .composed _ => guard (!assembled t)
  | .ordinary =>
    -- Interpolating a supplied hole can wrap one name several times.
    let hole := Family.inBraces t.text &&
      Family.inputName ((t.text.toSubstring.dropWhile (· == '{')).dropRightWhile (· == '}')).toString
    guard (hole || env.contains t.text)
  | .spelling _ | .privateWord .. => pure ()
  | _ => none
  lex.priorInput? env t t.text.length

private def Lexical.inputMarks (lex : Lexical) (env : Substitution.Bindings)
    (t : Token) : LocalMarks :=
  let marks := if let .composed marks := t.role then
    marks.map fun (i,m) =>
      let part := if i == 0 then t else component t i
      -- Either the component or its source input can name a new
      -- column. Across calls, retain the later declaration’s slot.
      let slot := lex.addressSite? env m part
      let own := if m.width == t.text.length then none else
        lex.priorInput? env part m.width (slot.elim 0 (·.1))
      let id? := own.bind (·.spelling?) <|> slot.map (·.2.2)
      (i,id?.elim m (fun id => {m with spelling? := some id}))
  else []
  -- A protected syntax input can leave a hole unchanged inside a
  -- longer name. Read its supplied column just like a whole operand.
  let extra : LocalMarks := if lex.supplied.isEmpty || !t.text.contains '{' then [] else
    foldHoles t (fun out i key =>
      if key == t.text || marks.any (fun (j,m) => j ≤ i && i < j + m.width) then out else
      match lex.priorInput? env (component t i) key.length with
      | some m => (i,m) :: out
      | none => out) []
  if extra.isEmpty then marks else
    (extra ++ marks).mergeSort fun a b => a.1 ≤ b.1

def Lexical.selectedWord (lex : Lexical) (env : Substitution.Bindings) (t : Token) : Token :=
  if let some mark := lex.wordInput? env t then {t with role := .composed [(0,mark)]} else
  match lex.inputMarks env t with
  | [] => t
  | marks => {t with role := .composed marks}

def Lexical.boundColumns (lex : Lexical) (parent : Option Context) (f : Family)
    (row : Array String × Nat) (width := 0) :=
  let (env,sites) := RowBinding.columns parent f row width
  lex.assigned env sites

private structure Compound where
  raw : String
  name : String
  id : String

private abbrev Compounds := List (((String × Nat) × String) × Compound)

/-- A supplied declaration can bind an entire interpolated operand.
    Keep its input address and both spellings until the next selection. -/
private def Lexical.compounds (lex : Lexical) (env : Substitution.Bindings) : Compounds :=
  lex.supplied.flatMap fun (line,columns) =>
    columns.filterMap fun (slot,formal) => do
      let header ← lex.rows[line-1]?
      let owner ← header.statement?
      let arg := if header.caller.contains formal then formal else Family.unbraced formal
      let text ← header.caller[arg]?
      let input := header.fragment.bind (·.keys[arg]?)
      let marks := input.elim [] (·.marks)
      let inside := fun (x : Nat × LocalMark) => x.2.width < text.length
      guard (text.contains '{' && (formal.front == '{' || !Family.bracedName text) ||
        marks.any inside || input.any (·.holes.any inside))
      let id_ := slotId line slot
      guard (env.contains (slotKey id_))
      let raw := if marks.isEmpty then text else
        (compose {(default : Token) with text} marks.reverse id fun _ _ name => (privateSymbol name,true)).text
      return ((owner,formal),⟨raw,Family.unbraced slot,id_⟩)

private def Compounds.parts? (names : Compounds) (lex : Lexical) (t : Token) : Option LocalMarks := do
  let marks ← match t.role with
    | .ordinary => some []
    | .composed parts => some parts
    | _ => none
  let row ← lex.rows[t.sourceLine-1]?
  let source := operand row t
  -- Each rendered private symbol extends the written operand by one character.
  let endings := if !t.text.contains Identifier.privatePrefix.front then [] else Id.run do
    let mut ends := []
    let mut pos := 0
    for part in (t.text.splitOn Identifier.privatePrefix).dropLast do
      pos := pos + part.length
      ends := pos :: ends
      pos := pos + Identifier.privatePrefix.length - 1
    return ends
  let rendered := fun i => i + endings.countP (· < i)
  let width := t.text.length-endings.length
  let written := if t.part matches .argument .. then source.inputOffsets width
    else row.inputOffsets source t.sourceColumn width
  let starts := 0 :: written.map rendered
  let inserted : LocalMarks := starts.filterMap fun i =>
    let origin := if i == 0 then source else operand row (component t i)
    (origin.uses row).findSome? fun (owner,used) => do
      let key ← match used with
        | .assembly | .malformed _ => none
        | .supplied key => some key
        | .selected key? => key?.filter (·.front != '{')
      let use := (owner,key)
      let name ← names.lookup use <|> if key.front == '{' then
        names.lookup (owner,Family.unbraced key) else none
      let part := t.text.drop i
      let width ← if part.startsWith name.raw then some name.raw.length else
        if part.startsWith name.name then some name.name.length else none
      -- A whole hole uses column lookup, including any new binder.
      guard (width != t.text.length || !Family.bracedName name.raw)
      return (i,{width,spelling? := some name.id,pending? := some (.via none [use])})
  guard (!inserted.isEmpty)
  let prior := marks.filter fun (i,_) => !inserted.any fun (j,m) => j ≤ i && i < j+m.width
  return (inserted ++ prior).mergeSort (·.1 ≤ ·.1)

def Lexical.selectedInput (lex : Lexical) (env : Substitution.Bindings) : Token → Token :=
  let names := lex.compounds env
  if names.isEmpty then lex.selectedWord env else fun t =>
    match names.parts? lex t with
    | none => lex.selectedWord env t
    | some marks =>
      let t := {t with role := .composed marks}
      -- The selected whole operand owns its leading component too.
      if (marks.lookup 0).any (·.width == t.text.length) then t else lex.selectedWord env t

def prepared (env : Substitution.Bindings) (ts : Array Token) (lex : Lexical) :=
  let index := pendingNames lex env ts
  if index.words.isEmpty && lex.supplied.isEmpty then ts else
    let select := lex.selectedInput env
    ts.mapIdx fun i t =>
      let t := if index.words.isEmpty then t else rename lex index env ts i t
      if lex.supplied.isEmpty then t else select t

@[inline] def apply (parent : Option Context) (f : Family) (row : Array String × Nat)
    (template : Array Token) (lex : Lexical) : Array Token × Context :=
  let (env,sites) := lex.boundColumns parent f row template.size
  let lex := {lex with cells := sites}
  let template := prepared env template lex
  let (bound,scopes) := walk template env 0 [] (Array.mkEmpty template.size) sites lex
  let fallback := parent.elim [] fun p => p.fallback.filter fun key => env.contains key && !f.names.contains key
  (bound,⟨template,env,scopes,fallback,lex,[]⟩)

/-- Select each row in source order. Statement and operand readers
    share the authored template, indentation and enclosing columns. -/
@[inline] abbrev foldM (outer : Option Context) (i line first : Nat) (source : Array Token) (removed : Nat)
    (f : Family) (tables : Family.Scope) (out : Array Token) (heading : Array Token)
    (visit : Array Token → Nat → Array Token → Context → Except String (Array Token)) :=
  let inputs := inputSlots tables.sites (outer.elim heading (·.template)) i f.names heading
  let parent := outer.map (·.enter i f.names inputs)
  let raw := parent.elim source fun p => p.body first source f.names tables.sites inputs
  let template := dedent (rowTemplate raw) removed
  let lex := lexical parent tables f.names line inputs
  let step := fun acc index row =>
    let (bound,context) := apply parent f (row,index) template lex
    visit acc index bound context
  -- A singleton can release the enclosing template before visiting its only copy.
  if one : f.rows.size = 1 then step out 0 f.rows[0]
  else Analysis.Indexed.foldlArrayM f.rows out step

end RowBinding
end Vive.Surface.Frame
