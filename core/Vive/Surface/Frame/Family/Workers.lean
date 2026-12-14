-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Parameters
import Vive.Source.Rows.Indented
import Vive.Surface.Frame.Family.Template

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

/-- Byte offsets counted from the end of each row. A cleanup initializer
    without a result also records the spelling that must resolve to `fn`. -/
abbrev WorkerSites := Array (List (Nat × Option String))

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

private def workerHead? (candidate : String → Bool) (ts : Array Token) (next : Option (Array Token)) :
    Option (Nat × List String × List Nat) := do
  let op ← ts.findIdx? (·.text == ":=")
  let head := op + if ts[op+1]?.any (·.text == "move") then 2 else 1
  guard (ts[head]?.any fun t => placeWord t.text || t.text.contains '{')
  let (names,types) ← Logical.workerHeader? ts head (next.any (nestedWorker ts))
  return (head,(names.map (Source.memberName ∘ Token.text)).filter candidate,types)

def collect (candidate : String → Bool) (body : Array String)
    (rows : Array (Array Token)) : WorkerSites := Id.run do
  let mut sites := #[]
  let mut stack : List (Nat × Option String × List String) := []
  let rows := rows.filter (·.size > 1)
  for j in [:rows.size] do
    let row := rows[j]!
    let first := row[0]!
    stack := stack.dropWhile (·.1 >= first.column)
    if stack.isEmpty && !row.any (·.text == ":=") then continue
    let ts := rowTemplate row
    let worker := workerHead? candidate ts rows[j+1]?
    if stack.isEmpty && !worker.any (fun (_,roles,_) => !roles.isEmpty) then continue
    for i in [:ts.size] do
      if let some (head,roles,types) := worker then
        if i == head+1 && !roles.isEmpty then stack := (first.column,workerKeyword? ts head,roles) :: stack
        if types.contains i then continue
      let t := ts[i]!
      let name := Source.memberName t.text
      for (_,head,roles) in stack do
        if roles.contains name then
          let remaining := (body[t.line-1]!.toSubstring.drop (t.column-1)).bsize
          while sites.size < t.line do sites := sites.push []
          sites := sites.modify (t.line-1) fun xs => (remaining,head) :: xs
  return sites

/-- A worker needs an expression arrow or an indented suite. Leave
    continued headers to the full lexical reader. -/
private def bodyCandidate (rows : Array String) : Bool := Id.run do
  let mut prior : Option Nat := none
  for row in rows do
    let code := row.toSubstring.trimLeft
    if code.isEmpty || code.front == '#' then continue
    let indent := code.startPos.byteIdx
    if prior.any (· < indent) then return true
    prior := none
    if !row.contains ':' || !row.contains '=' then continue
    if (row.splitOn "=>").length > 1 || row.contains '(' && Source.Rows.plainDepth code 0 != some 0 then return true
    prior := some indent
  return false

/-- Declaration templates can acquire columns in a nested selection. -/
def declarations (body : Array String) : WorkerSites :=
  if body.size > 1 && bodyCandidate body then
    collect (fun name => Identifier.valid name true) body (FragmentLocals.logicalRows body)
  else #[]

end WorkerSites
end Vive.Surface.Frame
