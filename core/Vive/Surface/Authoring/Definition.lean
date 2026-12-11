-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.FromToJson
import Vive.Source.LineLexer
import Vive.Surface.Document
import Vive.Surface.Frame.Logical.Header
import Vive.Surface.Syntax.Declarations

namespace Vive.Surface.Authoring
open Frame.Logical (explicitHeader)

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

def Document.valueRange (doc : Document) (d : Surface.Decl) : Definition :=
  let stop := offset doc d.span.2 + d.span.2.text.length
  {name := d.name.text, start := offset doc d.span.1,
   body := (d.bodySpan.map fun b => offset doc b.1).getD stop, stop}

private def declarationHead (tokens : Array Token) (start : Nat) : Option (Token × Token × Token) := do
  let row := explicitHeader (tokens.extract start (start+3))
  let first ← row[0]?
  let i := if ["pub","private","policy"].contains first.text then 1 else 0
  return (first,← row[i]?,← row[i+1]?)

/-- A parameter default stays inside the input group. A trailing result
    default can precede a second equals sign introducing the inline body. -/
private def inlineMarker? (tokens : Array Token) : Option Token := do
  let i ← Frame.Logical.bodyMarker? tokens true
  if Frame.Logical.Direct.afterDefault? tokens i == some "=" then
    (tokens.extract (i+1) tokens.size).find? (·.text == "=")
  else tokens[i]?

/-- For a braced frame keep visibility modifiers, which precede the
    physical header's site. The opening brace takes precedence over defaults. -/
def Document.frameRanges (chars : Document) (rows : Array (Array Token)) :
    Std.HashMap (Nat × Nat) Definition := Id.run do
  let tokens := rows.flatten
  let mut start := 0
  let mut depth := 0
  let mut block := none
  let mut ranges := {}
  for (t,i) in tokens.zipIdx do
    if depth == 0 && t.text == "{" then block := some t
    if t.text == "{" then depth := depth + 1
    if t.text == "}" then depth := depth - 1
    unless depth == 0 && (t.text == "}" || t.text == ";") do continue
    if let some (first,tag,name) := declarationHead tokens start then
      if ["fn","proc"].contains tag.text then
        if let some body := block <|> inlineMarker? (tokens.extract start i) then
          ranges := ranges.insert (tag.line,tag.column) {
            name := name.text, start := offset chars first, body := offset chars body,
            stop := offset chars t + 1 }
    start := i+1
    block := none
  return ranges

def Document.lineRanges (chars : Document) (rows : Array (Array Token)) :
    Std.HashMap (Nat × Nat) Definition := Id.run do
  let lines := (chars.text.splitOn "\n").toArray
  let last := fun i => chars.starts[i]! + (lines[i]!.dropRightWhile (· == '\r')).length
  let mut ranges := {}
  for (row,i) in rows.zipIdx do
    let some (t,head,name) := declarationHead row 0 | continue
    if t.column != 1 then continue
    unless ["fn","proc","implements"].contains head.text do continue
    let mut body := chars.starts[i+1]?.getD (last i)
    let mut stop := last i
    if head.text == "fn" then
      let mut indented := false
      for j in [i+1:lines.size] do
        if rows[j]!.isEmpty then continue
        unless lines[j]!.front.isWhitespace do break
        indented := true
        stop := last j
      unless indented do
        if let some marker := inlineMarker? row then body := offset chars marker
    else
      for j in [i+1:lines.size] do
        if Source.tokens lines[j]! == ["end"] then
          stop := last j
          break
    if stop ≥ body then
      ranges := ranges.insert (i+1,1) {name := name.text,start := chars.starts[i]!,body,stop}
  return ranges

end Vive.Surface.Authoring
