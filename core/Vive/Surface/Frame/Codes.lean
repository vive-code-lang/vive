-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Surface.Frame.Codes.Data
import Vive.Surface.Frame.Scalar
import Vive.Identifier.Qualified
import Vive.Source.RecordSyntax

/-! Read code declarations and expand qualified references in a token stream. -/
namespace Vive.Surface.Frame

structure CodeGroup.Builder where
  byName : Std.HashMap String Nat
  members : Array (String × Nat)
  seen : Std.HashSet Nat
  next : Nat

@[inline] def CodeGroup.parseMember (line : Source.Line) (token : String) (next : Nat) : Except String (String × Nat) := do
  let some (member,raw) := Text.splitFirst? token '=' | return (token,next)
  if raw.contains '=' then invalidCodeRow line s!"invalid code '{token}'"
  let some (.ofNat n) := integerConstant? raw
    | invalidCodeRow line s!"expected a nonnegative integer or scalar member for '{member}', got '{raw}'"
  return (member,n)

def CodeGroup.Builder.add (family : String) (line : Source.Line) (b : Builder) (token : String) :
    Except String Builder := do
  -- Release the builder before inserting so both indexes and the member array stay exclusive.
  let {byName,members,seen,next} := b
  let (member,value) ← CodeGroup.parseMember line token next
  unless Identifier.valid member do invalidCodeRow line s!"invalid code '{member}'"
  let (named,byName) := byName.containsThenInsert member value
  if named then invalidCodeRow line s!"duplicate code '{family}::{member}'"
  if value ≥ 2^64 then invalidCodeRow line s!"code '{member}' exceeds a word"
  let (assigned,seen) := seen.containsThenInsert value
  if assigned then invalidCodeRow line s!"duplicate value {value} in '{family}'"
  return {byName,seen,members := members.push (member,value),next := value+1}

/-- An attributed row starts with one member. Plain rows can list several. -/
def CodeGroup.Builder.row (family : String) (columns : Bool) (b : Builder) (line : Source.Line) : Except String Builder :=
  if columns then
    match line.words with
    | [] => .ok b
    | key :: _ => Builder.add family line b key
  else line.words.foldlM (Builder.add family line) b

def CodeGroup.Builder.start (body : Array Source.Line) (columns : Bool) : Builder :=
  let n := if columns then body.size - 1 else body.foldl (fun total row => total + row.words.length) 0
  ⟨.emptyWithCapacity n,.emptyWithCapacity n,.emptyWithCapacity n,0⟩

/-- Diagnose the written name while keeping the linked identity on the group. -/
def CodeGroup.read (d : Source.Declaration) (columns := (CodeColumns.schema? d).isSome) : Except String CodeGroup := do
  let family := d.header.words[1]!
  let name := d.sourceName?.getD family
  let b ← d.body.foldlM (CodeGroup.Builder.row name columns) (.start d.body columns) (start := columns.toNat)
  if b.members.isEmpty then invalidCodeRow d.header s!"empty code family '{name}'"
  return {family,site := d.header,byName := b.byName,members := b.members}

/-- Export resolved values so clients need no numbering rules. -/
def CodeGroup.header (group : CodeGroup) (d : Source.Declaration) : Source.Declaration :=
  if !(d.body.any fun row => row.words.any (·.contains '=')) then d else
    {d with body := (d.body.foldl row (#[],0)).1}
where
  @[inline] row (state : Array Source.Line × Nat) (line : Source.Line) :=
    let past := state.2 + line.words.length
    let words := group.members.foldr (fun (name,n) rest => s!"{name}={n}" :: rest) [] (start := past) (stop := state.2)
    (state.1.push {line with content := .text words},past)

def Codes.checkHeader (line : Source.Line) (name : String) (options : List String) : Except String Unit := do
  unless Identifier.valid name true do invalidCodeRow line "expected a code family name"
  match options with
  | [] => pure ()
  | ["c",symbol] =>
    unless symbol.startsWith "VIVE_CODES_" && symbol.length > 11 &&
        Identifier.valid symbol && !Vive.Text.hasPair symbol '_' do
      invalidCodeRow line s!"invalid C macro '{symbol}'. Use c VIVE_CODES_NAME without consecutive underscores"
  | _ => invalidCodeRow line "expected codes NAME [c VIVE_CODES_NAME]"

/-- Keep member order and any column data together through imports.
    A qualified member reference still resolves to its ordinal. -/
def Codes.declare (codes : Codes) (d : Source.Declaration) (attrs : Option CodeGroup.Attributes := none) :
    Except String (Codes × CodeGroup) := do
  let "codes" :: name :: options := d.header.words | invalidCodeRow d.header "expected a code family name"
  Codes.checkHeader d.header (SourceSlots.spelling name) options
  let group ← CodeGroup.read d attrs.isSome
  let group := attrs.elim group group.withAttributes
  return ({codes with direct := codes.direct.insert name group},group)

/-- Named rows contain labels or materialized values. A copied reference
    could resolve against a different catalog in every importing module. -/
private def unresolvedCell? (row : Source.Line) :=
  row.words.find? fun cell =>
    !Core.ByteLiterals.quoted cell && !Core.ByteLiterals.packed cell && Text.hasPair cell ':'

def checkNamedRow (row : Source.Line) : Except String Unit := do
  if let some cell := unresolvedCell? row then
    invalidCodeRow row s!"unresolved catalog value '{cell}' in named table"

def Codes.add (codes : Codes) (d : Source.Declaration) : Except String Codes := do
  if d.header.words.head? == some "codes" then return (← codes.declare d).1
  if d.words matches ["static","table",_] then
    for row in d.body do
      if let some cell := unresolvedCell? row then
        let file := row.file.getD "<source>"
        throw s!"unresolved table value '{cell}' in {file}, line {row.number}. Repack the library from source"
  return codes.includeTable d

namespace CodeColumns
open Source (Line Declaration)

def declare (codes : Codes) (d : Declaration) (names : Std.HashMap String String := {})
    (pending := false) : Except String (Codes × CodeGroup) :=
  codes.declare d ((schema? d).map fun _ => .source (Thunk.pure d) names pending)

def addHeader (codes : Codes) (d : Declaration) : Except String Codes := do
  if (schema? d).isNone then return ← codes.add d
  let (codes,group) ← codes.declare d (some (.compiled d))
  let _ ← group.columns.get.val
  return codes

def header (group : CodeGroup) (d : Declaration) (locate : Line → Line) : Except String Declaration := do
  if (schema? d).isNone then return group.header d
  Analysis.Indexed.foldlArrayM group.members d check
where
  @[inline] check (source : Declaration) (i : Nat) (member : String × Nat) : Except String Declaration :=
    if member.2 == i then .ok source
    else invalidCodeRow (locate source.body[i+1]!) "code columns use dense row numbers. Put a sparse wire code in a column"

end CodeColumns

inductive CodeRead where
  | ordinal
  | mask
  | column (name : ColumnName)
  | count
  deriving DecidableEq

/-- A family has a length, and a member has a mask. Quoting `mask` selects a column. -/
@[inline] def CodeRead.isProperty (whole : Bool) (field : String) : Bool :=
  if whole then Source.labelName field == "len" else field == "mask"

def CodeRead.suffix? (codes : Codes) (family field : String) : Option CodeRead :=
  if CodeRead.isProperty false field then some .mask
  else (codes.group? family).bind fun g => (g.column? (Source.labelName field)).map .column

structure CodeLabel where
  family : String
  member : String
  extra : Nat
  read : CodeRead

/-- Literal rows keep the protected spelling so a declaration can be
    read again as source. A statement may receive the entire selection
    as one token. Decode each family component in that case. -/
@[inline] def Codes.parts? (name : String) : Option (String × String) := do
  let (group,member) ← Source.memberParts? name
  let family := Source.labelPath group
  guard (Identifier.validPath family true)
  return (family,member)

def CodeLabel.joined? (name : String) (codes : Codes := {}) : Option CodeLabel := do
  let (family,key) ← Codes.parts? name
  if let some (member,field) := Identifier.qualified key then
    if member == "*" && CodeRead.isProperty true field then return ⟨family,member,0,.count⟩
    let member := Source.labelName member
    guard (Identifier.valid member true)
    return ⟨family,member,0,← CodeRead.suffix? codes family field⟩
  let key := Source.labelName key
  guard (Identifier.valid key true || key == "*")
  return ⟨family,key,0,.ordinal⟩

/-- Dots before `::` qualify the family. A dot after its member selects a column. -/
def CodeLabel.written? (name : String) (ts : Array Token) (i extra : Nat) : Option CodeLabel :=
  scan (Source.labelName name) i extra
where
  scan (family : String) (i extra : Nat) : Option CodeLabel :=
    if h : i+1 < ts.size then
      if ts[i].text == "::" then some ⟨family,Source.labelName ts[i+1].text,extra,.ordinal⟩
      else if ts[i].text == "." then
        scan (family ++ "." ++ Source.labelName ts[i+1].text) (i+2) (extra+2)
      else none
    else none
  termination_by ts.size - i

/-- Count the tokens after the first that belong to this code reference. -/
def Codes.codeAt? (name : String) (tokens : Array Token) (i : Nat) (codes : Codes := {}) : Option CodeLabel := do
  let ref ← CodeLabel.joined? name codes <|> CodeLabel.written? name tokens (i+1) 2
  let j := i+1+ref.extra
  if ref.read != .ordinal then return ref
  let next := tokens[j]?
  if next.any (·.text == ".") then
    let field := tokens[j+1]?
    if ref.member == "*" && field.any (fun t => CodeRead.isProperty true t.text) then
      return {ref with read := .count, extra := ref.extra + 2}
    if !tokens[j+2]?.any (·.text == "(") && Identifier.valid ref.member true then
      if let some term := field.bind (fun t => CodeRead.suffix? codes ref.family t.text) then
        return {ref with read := term, extra := ref.extra + 2}
  else if next.any (·.text == "[") && Identifier.valid ref.member true then
    return {ref with member := "*", read := .column ⟨ref.family,ref.member⟩}
  return ref

def CodeGroup.membership (group : CodeGroup) (site : Site) : Array Token :=
  group.test.get.val.map site.token

/-- A static expression or closed default needs the cell itself. Other
    expressions index the column's table after resolving the same name. -/
abbrev ColumnReader := CodeGroup → String → Nat → Except String String

def Codes.missingReference (codes : Codes) (token : Token) (name member : String) (read : CodeRead) :=
  if read == .count && (codes.definition? token.toSite).isSome then
    (SyntaxIssue.missing {token with text := name}).message
  else Codes.unknownFamily name (if member == "[" || read == .count then none else some member)

def Codes.expand (codes : Codes) (result : Array Token) (token : Token)
    (name member : String) (read : CodeRead) (readCell : Option ColumnReader) :
    SyntaxResult (Array Token) := do
  -- A dotted family can span several tokens. Keep its full name at
  -- the first token's site when reporting a failed reference.
  let fail {α : Type} (msg : String) : SyntaxResult α := .error ⟨{token with text := name},msg⟩
  if member == "*" then
    if let .column col := read then return result.push (col.token token.toSite)
  let some group := codes.group? name
    | fail (codes.missingReference token name member read)
  let literal := fun (n : Nat) => {token with text := toString n}
  if member == "[" && result.back?.any (·.text == "in") then
    return result.push {token with text := "["}
  if member == "*" then
    if read == .count then return result.push (literal group.members.size)
    unless result.back?.any (·.text == "in") do
      fail "use a whole code family after 'in'"
    return result ++ group.membership token.toSite
  match group.value name member (read == .mask) with
  | .error msg => fail msg
  | .ok value =>
    match read with
    | .column col =>
      match readCell with
      | none =>
        let site := token.toSite
        return result ++ #[(ColumnName.mk name col.field).token site,site.token "[",literal value,site.token "]"]
      | some atRow =>
        match atRow group col.qualified value with
        | .ok cell => return result.push {token with text := cell}
        | .error msg => fail msg
    | _ => return result.push (literal value)

/-- Bind each selected catalog at its lexical site. -/
def Codes.bindReferences (codes : Codes) (tokens : Array Token)
    (readCell : Option ColumnReader) (before? : Option Nat := none) : SyntaxResult (Array Token) :=
  if tokens.any (fun t => t.text == "::" || t.operandName.text.contains ':') then go 0 none #[] 0
  else .ok tokens
where
  go (i : Nat) (subset : Option (String × Token)) (result : Array Token) (skip : Nat) :
      SyntaxResult (Array Token) := do
    if h : i < tokens.size then
      let token := tokens[i]
      -- Bare members use the subset's scope. Elsewhere only a joined
      -- name or a qualifier can start a code reference.
      let name := token.operandName.text
      let next := tokens[i+1]?.elim "" Token.text
      let dot := next == "."
      -- When a dotted path has no selector, its remaining components
      -- cannot start a written reference either. Still read joined names.
      let rest := if subset.isNone && dot then i+3 else skip
      if subset.isNone && !name.contains ':' && (skip == i+1 || !(next == "::" || dot)) then
        go (i+1) none (result.push token) rest
      else
        let source := subset.elim token Prod.snd
        let context := codes.atSite source.toSite before?
        let label := match subset with
          | none => Codes.codeAt? name tokens i context
          | some (family,_) =>
            if token.text == "," || token.text == "]" then none else some ⟨family,Source.labelName name,0,.ordinal⟩
        if let some ⟨name,member,extra,read⟩ := label then
          let result ← context.expand result token name member read readCell
          go (i+1+extra) (if member == "[" then some (name,token) else subset) result skip
        else go (i+1) (if token.text == "]" then none else subset) (result.push token) rest
    else return result
  termination_by tokens.size - i

def Codes.resolveWith (codes : Codes) (path : String) (tokens : Array Token)
    (readCell : Option ColumnReader) (before? : Option Nat := none) :=
  SyntaxResult.inFile path (codes.bindReferences tokens readCell before?)

def Codes.resolve (codes : Codes) (path : String) (tokens : Array Token) :=
  codes.resolveWith path tokens none

end Vive.Surface.Frame
