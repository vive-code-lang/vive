-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Calls
import Vive.Surface.Frame.Logical.Layout.Line
import Vive.Surface.Frame.Operands

/-! Expand a written member list before the ordinary typed statement
    reader and its independent correspondence reader. Each operand keeps
    its source tokens so name resolution happens at the individual write. -/
namespace Vive.Surface.Frame.Logical.Updates

/-- Preserve the operand for its typed lexical scope. Generic arguments on
    calls use the expression reader's angle lookahead. -/
private def operand (stops : List String) : Parse (Array Token) := do
  let before ← get
  let mut closing := []
  repeat
    let t ← Surface.peek
    if closing.isEmpty && stops.contains t.text then break
    if t.text == "<eof>" || t.text == ";" then Surface.syntaxError t "incomplete field update"
    discard Surface.take
    match t.text with
    | "(" => closing := ")" :: closing
    | "[" => closing := "]" :: closing
    | ")" | "]" =>
      unless closing.head? == some t.text do Surface.syntaxError t s!"unexpected {t.text} in field update"
      closing := closing.tail!
    | _ => discard <| Surface.Parser.applicationName t
  let stop := (← get).pos
  if stop == before.pos then Surface.syntaxError (← Surface.peek) "expected an expression"
  return before.tokens.extract before.pos stop

/-- Preserve the selected indices across operations that can edit them. The
    private name refers to one subscript in the expanded procedure body. -/
private def receiver : Parse (Array Token × Array Token) := do
  let mut target := #[← Surface.take]
  let mut saved := #[]
  repeat
    let t ← Surface.peek
    if t.text == "." then
      target := target.push (← Surface.take)
      target := target.push (← parseName)
    else if t.text == "[" then
      target := target.push (← Surface.take)
      let start := (← get).pos
      let tokens ← operand ["]"]
      if tokens.size == 1 && tokens[0]!.text.front.isDigit then target := target ++ tokens
      else
        let at_ := t.toSite.token
        let slot := at_ (privateSymbol (privateStem ++ s!"#index{start}"))
        saved := saved ++ #[at_ "let",slot,at_ ":",at_ "word",at_ "="] ++ tokens ++ #[at_ ";"]
        target := target.push slot
      target := target.push (← Surface.peek)
      Surface.expect "]"
    else break
  return (target,saved)

private def members : Parse (Array Token) := do
  Surface.expect "set"
  let (target,preamble) ← receiver
  Surface.expect "("
  let mut out := preamble
  let mut seen := []
  repeat
    let key ← Surface.Parser.fieldLabel
    if seen.contains key.text then Surface.syntaxError key s!"duplicate field '{key.text}'"
    seen := key.text :: seen
    let at_ := key.toSite.token
    let value ← if ← Surface.accept ":" then operand [",", ")"] else pure #[key]
    let row ← liftM (Layout.emit (← get).path (target ++ #[at_ ".",key,at_ "="] ++ value) false)
    out := out ++ row.tokens
    if row.ending matches .semi _ then out := out.push (at_ ";")
    unless ← Surface.accept "," do break
  Surface.expect ")"
  Surface.expect ";"
  return out

/-- Syntax only needs the boundaries of the written operands. The typed
    reader later decides whether a keyword in a name position is in scope. -/
def expand (path : String) (tokens : Array Token) : Except String (Array Token) := do
  let mut last := 0
  let mut out := #[]
  for i in [:tokens.size] do
    if i < last || !Calls.recordUpdate tokens i tokens.size then continue
    match members {path,tokens,pos := i,logicalFrame := true} with
    | .error e _ => throw e
    | .ok rows c =>
      out := out ++ tokens.extract last i ++ rows
      last := c.pos
  if last == 0 then return tokens
  return out ++ tokens.extract last tokens.size

end Vive.Surface.Frame.Logical.Updates
