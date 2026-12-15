-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Parameters
import Vive.Source.Rows.Indented
import Vive.Surface.IntegerOp
import Vive.Surface.Frame.Family.Cells
import Vive.Surface.Frame.SourcePositions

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
  inherited? : Option String := none

abbrev WorkerSites := Array (List WorkerSite)

namespace WorkerSites

/-- A nested call or array can contain a selection arrow. Only
    a leading arm arrow can replace the worker's indented body. -/
private def nestedWorker (ts next : Array Token) : Bool := Id.run do
  if next[0]!.column ≤ ts[0]!.column then return false
  let mut depth := 0
  for t in next do
    if depth == 0 && (t.text matches "=>" | ":=") then return t.text == ":="
    depth := Source.Rows.listDepth depth t.text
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
  roles : Std.HashMap String String
  types : Std.HashSet Nat
  binding : Nat
  words : Array Token
  inherits : Bool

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
    let roles := names.filterMap fun t =>
      let key := Source.memberName t.text
      if binds key then some (key,t.text) else none
    let inherits := Logical.inheritsWorker ts head
    return ⟨head,conditions,.ofList roles,.ofList types,op,ts,inherits⟩
  if !moved then return (read first).toList
  let second := (read (first+1)).toList
  if choice?.isNone then return second
  return (read first).toList ++ second

/-- Only ungrouped inputs can supply a worker's binding or body arrow.
    Read these positions once, even when both operators are supplied. -/
private def operatorInputs (inputs : Std.HashSet String) (ts : Array Token) : Array Nat := Id.run do
  if inputs.isEmpty then return #[]
  let mut positions := #[]
  let mut depth := Source.Rows.listDepth 0 ts[0]!.text
  for i in [1:ts.size-1] do
    let key := ts[i]!.text
    depth := Source.Rows.listDepth depth key
    if depth == 0 && input inputs.contains key then positions := positions.push i
  return positions

private def workerHeads (candidate : String → Bool) (inputs : Std.HashSet String)
    (ts : Array Token) (nested : Bool) (commands? : Option (Std.HashMap String Bool) := none) :
    List Head := Id.run do
  -- Fragment arguments may themselves supply both worker operators.
  if ts[0]!.text == "expand" && keywordAt ts 1 && !candidate "expand" then return []
  -- A fixed selector binds its labels. Its cells can supply worker
  -- operators to the body, but none introduces a worker on this row.
  if ts[0]!.text == "static" && (ts[1]!.text matches "for" | "expand") &&
      !candidate "static" && !candidate ts[1]!.text then return []
  let binding := ts.findIdx? (·.text == ":=")
  -- A fixed call opener cannot introduce a worker. Statement commands
  -- include static columns, which may supply `fn` or `move` here.
  if let some commands := commands? then
    if let some i := binding then
      let key := ts[i+1]!.text
      unless (key matches "fn" | "move") || commands.contains key || input candidate key do return []
  let supplied := operatorInputs inputs ts
  let written := nested || ts.any (·.text == "=>")
  let mut heads := []
  for op in binding.elim supplied (fun i => #[i]) do
    if !keywordAt ts (op+1) then continue
    if written then
      let workers := atKeyword candidate ts nested op
      unless workers.isEmpty do
        heads := workers ++ heads
        continue
    for i in supplied do
      let key := ts[i]!.text
      if i < op+2 || key == ts[op]!.text then continue
      -- Only `>>` can also complete a signature by closing type arguments.
      if (IntegerOp.parse? ts[i-1]!.text).any (· != .shiftR) then continue
      let alternate := ts.set! i {ts[i]! with text := "=>"}
      let workers := atKeyword candidate alternate nested op
      heads := workers.map (fun h => {h with conditions := ⟨key,"=>",true⟩ :: h.conditions}) ++ heads
  return heads

/-- Return the binding and keyword positions in each possible heading with its body arrow resolved. -/
def headings (inputs : Std.HashSet String) (ts : Array Token) (nested : Bool)
    (allows : String → String → Bool) : Array (Nat × Nat × Array Token) :=
  (workerHeads inputs.contains inputs ts nested).toArray.filterMap fun h => do
    guard (h.conditions.all fun c => !c.present || allows c.key c.token)
    return (h.binding,h.start,h.words)

def collect (candidate : String → Bool) (inputs body : Array String)
    (rows : Array (Array Token)) (commands? : Option (Std.HashMap String Bool) := none) : WorkerSites := Id.run do
  let inputs := Std.HashSet.ofArray inputs
  let mut sites := #[]
  let mut line : (text : String) × SourcePositions text := ⟨"",none⟩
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
    let workers := if header then workerHeads candidate inputs ts nested commands? else []
    if stack.isEmpty && !workers.any (fun w => w.inherits || !w.roles.isEmpty) then continue
    for i in [:ts.size] do
      for w in workers do
        if i == w.start+1 && (w.inherits || !w.roles.isEmpty) then stack := (first.column,w) :: stack
      let typed := workers.filterMap fun w => if w.types.contains i then some w.conditions else none
      if typed.any (·.isEmpty) then continue
      let t := ts[i]!
      let name := Source.memberName t.text
      for (indent,w) in stack do
        let role? := w.roles[name]?
        -- Typed places use public labels. Text and columns keep their spelling.
        -- Remember a literal range until its required roles are known.
        let written := t.text == ".." || role?.any fun key => key == t.text || commands?.isSome && !inputs.contains name
        if written || role?.isNone && w.inherits && candidate name then
          if indent == first.column && w.types.contains i then continue
          let annotations := if indent == first.column then [] else typed
          let text := body[t.line-1]!
          if text != line.1 then line := ⟨text,SourcePositions.build text⟩
          let remaining := (line.2.suffix (t.column-1)).bsize
          while sites.size < t.line do sites := sites.push []
          let inherited? := if written then none else some t.text
          sites := sites.modify (t.line-1) fun xs => ⟨remaining,w.conditions,annotations,inherited?⟩ :: xs
  return sites

/-- Initial bytes only rule out impossible matches. -/
@[inline] private def initial (c : UInt8) : UInt64 :=
  1 <<< (c.toUInt64 &&& 63)

/-- A written role precedes the body arrow. Inherited roles can first
    appear after it, and an input can supply the arrow. -/
private def mentions (row : String) (keys : Array String) (starts : UInt64) (i : Nat)
    (seen paren := false) : Bool :=
  if h : i < row.utf8ByteSize then
    let b := row.getUtf8Byte i h
    let nameByte := fun c => Lexer.letter c || Lexer.digit c
    let key := initial b &&& starts != 0 && (i == 0 || !nameByte (Lexer.byteAt row (i-1))) && keys.any fun k =>
      let j := i + k.utf8ByteSize
      !nameByte (Lexer.byteAt row j) && row.substrEq ⟨i⟩ k 0 k.utf8ByteSize
    let arrow := b == Lexer.ascii '=' && Lexer.byteAt row (i+1) == Lexer.ascii '>'
    if b == Lexer.ascii '{' || seen && (key || arrow) then true
    else mentions row keys starts (i+1) (seen || key || arrow) (paren || b == Lexer.ascii '(')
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
