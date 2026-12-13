-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.FromToJson
import Vive.Source.LineLexer
import Vive.Source.Rows
import Vive.Surface.Document
import Vive.Surface.Frame.Logical.Header
import Vive.Surface.Frame.Logical.Rows

namespace Vive.Surface.Authoring

/-- Half-open Unicode scalar offsets into the exact authored file. -/
structure Definition where
  name : String
  start : Nat
  body : Nat
  stop : Nat
  modeSite : Option Nat := none
  deriving Inhabited, Lean.ToJson

private def offset (doc : Document) (t : Token) :=
  doc.starts[t.line-1]! + t.column-1

private def declarationHead (tokens : Array Token) (start : Nat) : Option (Token × Token × Token) := do
  let row := tokens.extract start (start+4)
  let first ← row[0]?
  let i := Frame.Logical.nameIndex row - 1
  return (first,← row[i]?,← row[i+1]?)

/-- Use the same header boundary for context, inspection and body edits. -/
def inlineMarker? (tokens : Array Token) : Option Token := do
  let i ← Frame.Logical.bodyMarker? tokens
  tokens[i]?

private def nesting (row : Array Token) (depth : Nat) :=
  row.foldl (fun n t => Frame.Logical.Rows.depthAfter t.text n) depth

/-- The tokens of one logical row and the first physical row after it. -/
def continuedRow (rows : Array (Array Token)) (i : Nat) (limit := rows.size) : Array Token × Nat := Id.run do
  let mut header := rows[i]!
  let mut depth := nesting header 0
  for j in [i+1:limit] do
    if depth == 0 then return (header,j)
    depth := nesting rows[j]! depth
    header := header ++ rows[j]!
  return (header,limit)

def Document.lineRanges (chars : Document) (rows : Array (Array Token)) :
    Std.HashMap (Nat × Nat) Definition := Id.run do
  let lines := Source.Rows.fields chars.text
  let last := fun i => chars.starts[i]! + (lines[i]!.dropRightWhile (· == '\r')).length
  let mut ranges := {}
  for (row,i) in rows.zipIdx do
    let some (t,head,name) := declarationHead row 0 | continue
    if t.column != 1 then continue
    unless ["fn","proc","implements"].contains head.text do continue
    let structured := head.text == "fn" || Source.structuredProc lines[i]!.toSubstring ||
      (head.text == "implements" && row[2]?.any (·.text == "("))
    let (header,next) := if structured then continuedRow rows i lines.size else (row,i+1)
    let mut stop := last (next-1)
    let mut body := chars.starts[next]?.getD stop
    if structured then
      let mut depth := 0
      let mut indented := false
      for j in [next:lines.size] do
        if rows[j]!.isEmpty then continue
        if depth == 0 && !lines[j]!.front.isWhitespace then break
        depth := nesting rows[j]! depth
        indented := true
        stop := last j
      unless indented do
        if let some marker := inlineMarker? header then body := offset chars marker
    else
      for j in [i+1:lines.size] do
        if Source.tokens lines[j]! == ["end"] then
          stop := last j
          break
    if stop ≥ body then
      -- prepareHeader drops pub before recording the site. Keep it in the editable text.
      let site := if structured && t.text == "pub" then row[1]! else t
      ranges := ranges.insert (i+1,site.column) {name := name.text,start := chars.starts[i]!,body,stop}
  return ranges

/-- Empty endpoint tokens encode a half-open interval in the source document. -/
private def Document.endpoint (doc : Document) (i : Nat) : Token :=
  let line := Analysis.partitionPoint doc.starts (· ≤ i)
  (Site.atPosition line (i - doc.starts[line-1]! + 1)).token ""

/-- A generated declaration or a raw instruction sequence has no typed edit body. -/
def Document.bodies (doc : Document) (rows : Array (Array Token)) :
    Std.HashMap (Nat × Nat) (Token × Bool × (Token × Token)) := Id.run do
  let mut out := {}
  for ((line,col),d) in doc.lineRanges rows do
    let row := rows[line-1]!
    let some (first,head,name) := declarationHead row 0 | continue
    unless head.text == "fn" || (head.text == "implements" && row[2]?.any (·.text == "(")) do continue
    out := out.insert (line,col) (name,first.text == "pub",doc.endpoint d.body,doc.endpoint d.stop)
  return out

end Vive.Surface.Authoring
