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

def Document.lineRanges (chars : Document) (rows : Array (Array Token)) :
    Std.HashMap (Nat × Nat) Definition := Id.run do
  let lines := Source.Rows.fields chars.text
  let last := fun i => chars.starts[i]! + (lines[i]!.dropRightWhile (· == '\r')).length
  let mut ranges := {}
  for (row,i) in rows.zipIdx do
    let some (t,head,name) := declarationHead row 0 | continue
    if t.column != 1 then continue
    unless ["fn","proc","implements"].contains head.text do continue
    let mut body := chars.starts[i+1]?.getD (last i)
    let mut stop := last i
    let structured := head.text == "fn" || Source.structuredProc lines[i]!.toSubstring ||
      (head.text == "implements" && row[2]?.any (·.text == "("))
    if structured then
      let nesting := fun (n : Nat) (t : Token) => Frame.Logical.Rows.depthAfter t.text n
      let mut depth := row.foldl nesting 0
      let mut header := row
      let mut next := i+1
      for j in [i+1:lines.size] do
        if depth == 0 then break
        depth := rows[j]!.foldl nesting depth
        header := header ++ rows[j]!
        stop := last j
        next := j+1
        body := chars.starts[next]?.getD stop
      let mut indented := false
      for j in [next:lines.size] do
        if rows[j]!.isEmpty then continue
        if depth == 0 && !lines[j]!.front.isWhitespace then break
        depth := rows[j]!.foldl nesting depth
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
