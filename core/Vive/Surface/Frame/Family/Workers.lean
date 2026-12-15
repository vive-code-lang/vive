-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Parameters
import Vive.Source.Rows.Indented
import Vive.Surface.IntegerOp
import Vive.Surface.Frame.Family.Cells

/-! Find written worker roles before expanding syntax inputs or static rows. -/
namespace Vive.Surface.Frame

/-- Parentheses keep an initializer open across physical rows. -/
def FragmentLocals.logicalRows (body : Array String) : Array (Array Token) := Id.run do
  let mut rows := #[]
  let mut pending := #[]
  let mut depth := 0
  for i in [:body.size] do
    let .ok tokens := lex "" body[i]! (i+1) | continue
    for t in tokens do depth := Logical.Rows.depthAfter t.text depth
    let row := if pending.isEmpty then tokens else pending ++ tokens
    if depth == 0 then
      rows := rows.push row
      pending := #[]
    else pending := row.pop
  return rows

/-- Whether a template input must supply a particular declaration
    token for a written role to belong to this worker. -/
structure WorkerCondition where
  key : String
  token : String
  present : Bool

/-- A role occurrence counts bytes from the end of its row. An inner
    header may use the same spelling in a type under different inputs. -/
structure WorkerSite where
  distance : Nat
  conditions : List WorkerCondition
  annotations : List (List WorkerCondition)

abbrev WorkerSites := Array (List WorkerSite)

namespace WorkerSites

/-- A nested call or array can contain a selection arrow. Only
    a leading arm arrow can replace the worker's indented body. -/
private def nestedWorker (ts next : Array Token) : Bool := Id.run do
  if next[0]!.column ≤ ts[0]!.column then return false
  let mut depth := 0
  for t in next do
    match t.text with
    | "(" | "[" => depth := depth+1
    | ")" | "]" => depth := depth-1
    | "=>" | ":=" => if depth == 0 then return t.text == ":="
    | _ => pure ()
  return true

/-- A cleanup initializer with no written result can also be a
    constructor. Let its supplied keyword decide. -/
private def workerKeyword? (ts : Array Token) (head : Nat) : Option String :=
  if ts[0]!.text != "using" || ts[head]!.text == "fn" then none else
    let result := Logical.Layout.Line.firstIndex? ts (fun i t =>
      t.text == "=>" || t.text == "->" || t.text == ":" && ts[i-1]!.text == ")") (head+1)
    if result.isSome then none else some ts[head]!.text

private structure Head where
  start : Nat
  conditions : List WorkerCondition
  roles : List String
  types : List Nat

@[inline] private def input (bound : String → Bool) (name : String) :=
  bound (Source.memberName name) || name.contains '{'

/-- In a compact header a role can open fields with `(a b)` or
    `(..)`. An empty or typed input list belongs to the keyword. -/
private def keywordInputs (ts : Array Token) (i : Nat) : Bool :=
  ts[i]?.any (·.text == "(") &&
    (Logical.Layout.Line.firstIndex? ts (fun _ t => t.text matches ":" | "(" | ")" | "..") (i+1)).any fun j =>
      match ts[j]!.text with
      | ")" => j == i+1
      | ".." => !ts[j+1]?.any (·.text == ")")
      | _ => true

@[inline] private def keywordAt (ts : Array Token) (i : Nat) :=
  ts[i]?.any fun t => placeWord t.text || t.text.contains '{'

private def atKeyword (candidate : String → Bool)
    (ts : Array Token) (nested : Bool) (op : Nat) :
    List Head := Id.run do
  let first := op+1
  let opener := ts[first]!.text
  let supplied := input candidate opener
  let next := keywordAt ts (first+1)
  let paired := next && keywordInputs ts (first+2)
  let moved := paired || (opener == "move" || supplied) && next
  -- After a literal `move`, the next input can supply `fn` or
  -- begin a compact signature when a later row binds `move` itself.
  let choice? := if !moved || paired then none else if supplied then some (opener,"move")
    else if candidate (Source.memberName ts[first+1]!.text) then some (ts[first+1]!.text,"fn") else none
  let read (head : Nat) : Option Head := do
    let (names,types) ← Logical.workerHeader? ts head nested
    let conditions : List WorkerCondition := (workerKeyword? ts head).toList.map fun key => ⟨key,"fn",true⟩
    let conditions := choice?.elim conditions fun (key,token) => ⟨key,token,head != first⟩ :: conditions
    let conditions := if ts[op]!.text == ":=" then conditions else ⟨ts[op]!.text,":=",true⟩ :: conditions
    -- A supplied command that expands a fragment binds no new roles.
    let conditions := if op > 1 && keywordAt ts 1 && input candidate ts[0]!.text then
      ⟨ts[0]!.text,"expand",false⟩ :: conditions else conditions
    -- A column can supply a keyword and a worker can then bind that
    -- same name. Its role starts after the last keyword.
    let binds (name : String) := candidate name || paired &&
      (name == Family.roleKey opener || name == Family.roleKey ts[head]!.text)
    return ⟨head,conditions,(names.map (Source.memberName ∘ Token.text)).filter binds,types⟩
  if !moved then return (read first).toList
  let second := (read (first+1)).toList
  if choice?.isNone then return second
  return (read first).toList ++ second

/-- A supplied expression arrow can end a written signature. Save
    that reading only for iterations which supply the arrow. -/
private def atOperator (candidate : String → Bool) (inputs : Array String)
    (ts : Array Token) (nested : Bool) (op : Nat) :
    List Head := Id.run do
  if !keywordAt ts (op+1) then return []
  -- An arrow inside a call or a list does not close the worker header.
  if nested || ts.any (·.text == "=>") then
    let written := atKeyword candidate ts nested op
    unless written.isEmpty do return written
  if inputs.isEmpty then return []
  -- A nested static row can supply the keyword while a declared
  -- input supplies the arrow.
  let mut heads := []
  let binding := ts[op]!.text
  for i in [op+2:ts.size-1] do
    let key := ts[i]!.text
    -- One input cannot supply both `:=` and `=>`.
    if key == binding || !input inputs.contains key then continue
    -- An arithmetic operator still needs its right operand. Only `>>`
    -- can also complete a signature by closing nested type arguments.
    if (IntegerOp.parse? ts[i-1]!.text).any (· != .shiftR) then continue
    let alternate := ts.set! i {ts[i]! with text := "=>"}
    let workers := atKeyword candidate alternate nested op
    heads := workers.map (fun h => {h with conditions := ⟨key,"=>",true⟩ :: h.conditions}) ++ heads
  return heads

private def workerHeads (candidate : String → Bool) (inputs : Array String)
    (ts : Array Token) (nested : Bool) :
    List Head := Id.run do
  -- Fragment arguments may themselves supply both worker operators.
  if ts[0]!.text == "expand" && keywordAt ts 1 && !candidate "expand" then return []
  -- A fixed selector binds its labels. Its cells can supply worker
  -- operators to the body, but none introduces a worker on this row.
  if ts[0]!.text == "static" && (ts[1]!.text matches "for" | "expand") &&
      !candidate "static" && !candidate ts[1]!.text then return []
  if let some op := ts.findIdx? (·.text == ":=") then return atOperator candidate inputs ts nested op
  if inputs.isEmpty then return []
  let mut heads := []
  for i in [1:ts.size-1] do
    let key := ts[i]!.text
    if input inputs.contains key then
      heads := atOperator candidate inputs ts nested i ++ heads
  return heads

def collect (candidate : String → Bool) (inputs body : Array String)
    (rows : Array (Array Token)) : WorkerSites := Id.run do
  let mut sites := #[]
  let mut stack : List (Nat × Head) := []
  let rows := rows.filter (·.size > 1)
  for j in [:rows.size] do
    let row := rows[j]!
    let first := row[0]!
    stack := stack.dropWhile (·.1 >= first.column)
    let nested := rows[j+1]?.any (nestedWorker row)
    let header := nested || row.any fun t =>
      (t.text matches "=>" | ":=") || !inputs.isEmpty && (t.text == "{" || inputs.contains (Source.memberName t.text))
    if stack.isEmpty && !header then continue
    let ts := rowTemplate row
    let workers := if header then workerHeads candidate inputs ts nested else []
    if stack.isEmpty && !workers.any (fun w => !w.roles.isEmpty) then continue
    for i in [:ts.size] do
      for w in workers do
        if i == w.start+1 && !w.roles.isEmpty then stack := (first.column,w) :: stack
      let typed := workers.filterMap fun w => if w.types.contains i then some w.conditions else none
      if typed.any (·.isEmpty) then continue
      let t := ts[i]!
      let name := Source.memberName t.text
      for (indent,w) in stack do
        if w.roles.contains name then
          if indent == first.column && w.types.contains i then continue
          let annotations := if indent == first.column then [] else typed
          let remaining := (body[t.line-1]!.toSubstring.drop (t.column-1)).bsize
          while sites.size < t.line do sites := sites.push []
          sites := sites.modify (t.line-1) fun xs => (⟨remaining,w.conditions,annotations⟩ : WorkerSite) :: xs
  return sites

/-- Initial bytes only rule out impossible matches. -/
@[inline] private def initial (c : UInt8) : UInt64 :=
  1 <<< (c.toUInt64 &&& 63)

/-- A role in a flat worker header precedes an arrow. An input can
    itself supply that arrow. Holes and continuations need the lexer. -/
private def mentions (row : String) (keys : Array String) (starts : UInt64) (i : Nat)
    (seen paren := false) : Bool :=
  if h : i < row.utf8ByteSize then
    let b := row.getUtf8Byte i h
    let nameByte := fun c => Lexer.letter c || Lexer.digit c
    let key := initial b &&& starts != 0 && keys.any fun k =>
      let j := i + k.utf8ByteSize
      if h : j < row.utf8ByteSize then
        !nameByte (row.getUtf8Byte j h) && row.substrEq ⟨i⟩ k 0 k.utf8ByteSize &&
          (i == 0 || !nameByte (Lexer.byteAt row (i-1)))
      else false
    let arrow := b == Lexer.ascii '=' && Lexer.byteAt row (i+1) == Lexer.ascii '>'
    if b == Lexer.ascii '{' || seen && (key || arrow) then true
    else mentions row keys starts (i+1) (seen || key) (paren || b == Lexer.ascii '(')
  else paren && Source.Rows.plainDepth row.toSubstring 0 != some 0
termination_by row.utf8ByteSize - i

private def marker (row : String) (a b : Char) (i : Nat) : Bool :=
  if h : i+1 < row.utf8ByteSize then
    row.getUtf8Byte i (by omega) == Lexer.ascii a && row.getUtf8Byte (i+1) h == Lexer.ascii b ||
      marker row a b (i+1)
  else false
termination_by row.utf8ByteSize - i

/-- A worker needs an expression arrow or an indented suite. Leave
    continued headers to the full lexical reader. -/
private def bodyCandidate (rows inputs : Array String) : Bool := Id.run do
  let starts := inputs.foldl (fun bits key => bits ||| initial (Lexer.byteAt key 0)) 0
  let mut selected := false
  let mut margin : Option Nat := none
  let mut prior : Option Nat := none
  for row in rows do
    let code := row.toSubstring.trimLeft
    if code.isEmpty || code.front == '#' then continue
    let indent := code.startPos.byteIdx
    if prior.any (· < indent) then return true
    prior := none
    if !inputs.isEmpty then
      -- A declaration selector nests whole headers. Only a suite
      -- under a declaration can bind a worker to a selected name.
      if (Source.RowHead.after? code "static").isSome then
        if margin.any (· < indent) then return true
        selected := true
        margin := none
        continue
      if !margin.any (· < indent) then
        margin := some indent
        continue
      if selected || mentions row inputs starts indent then return true
      prior := some indent
      continue
    if !marker row ':' '=' indent then continue
    if marker row '=' '>' indent || row.contains '(' && Source.Rows.plainDepth code 0 != some 0 then return true
    prior := some indent
  return false

/-- Declaration templates can acquire columns in a nested selection. -/
def declarations (body : Array String) (inputs : Array String := #[]) : WorkerSites :=
  if body.size > 1 && bodyCandidate body inputs then
    collect (fun name => Identifier.valid name true) inputs body (FragmentLocals.logicalRows body)
  else #[]

end WorkerSites
end Vive.Surface.Frame
