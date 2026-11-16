-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Expressions
import Vive.Source.Targets

namespace Vive.Surface.Frame

private def continuation : Compile (List String) := do
  if ← accept "?" then return ["?"]
  if ← accept "else" then return ["else",(← name).text]
  if ← accept "->" then
    let mut labels := #[(← name).text]
    while ← accept "," do labels := labels.push (← name).text
    return "->" :: labels.toList
  return []

private def operation : Compile Unit := do
  let start ← peek
  let invoke ← accept "invoke"
  let op ← wordsUntil ["("]
  let raw ← arguments
  let words := if invoke then "call" :: op :: raw else op :: raw
  let targets := Source.Targets.indices words
  let mut out := #[]
  for (w,i) in words.zipIdx do
    out := out.push (← if i == 0 || targets.contains i then pure w else resolveArgument w)
  let suffix ← continuation
  expect ";"
  emit start.toSite (out.toList ++ suffix)

private def localPlaces : Compile Unit := do
  expect "let"
  repeat
    let n ← name
    discard <| accept "?"
    let ty ← if ← accept ":" then wordsUntil [",",";","="] else pure ""
    let dst ← declare n ty
    if ← accept "=" then expressionInto dst
    if !(← accept ",") then break
  expect ";"

/-- A returned scalar is copied; a move explicitly consumes its origin. Stage
    each RHS before publishing to the frame, including retained places. -/
private def returns (site : Site) : Compile Unit := do
  let arm ← take
  unless arm.text == "ok" || arm.text == "err" do problem arm "expected return ok or return err"
  let sig := (← get).signature
  let exit_ := if arm.text == "ok" then sig.ok else sig.err
  let explicitNames := exit_.fields.filterMap fun s =>
    if s.startsWith "@" || s.startsWith "%" then none else some ((s.splitOn ":").head!)
  let available := (sig.exitFields exit_).map fun s => (s.splitOn ":").head!
  let mut writes : Array (String × String × Bool) := #[]
  if (← accept "(") && !(← accept ")") then
    repeat
      let t ← peek
      let dst ← if (← peekAt 1).text == "=" then do
        let n ← name
        expect "="
        unless available.contains n.text || available.any (·.startsWith "%") do
          problem n s!"{n.text} is not present on the {arm.text} exit"
        pure n.text
      else match explicitNames[writes.size]? with
        | some n => pure n
        | none => problem t s!"no positional place on the {arm.text} exit"
      if writes.any (·.1 == dst) then problem t s!"duplicate return destination '{dst}'"
      let moving := (← peek).text == "move" && (← peekAt 1).text == "("
      let tmp ← if moving then do
        expect "move"; expect "("
        let src ← resolve (← name).text
        expect ")"
        let ty := ((← placeType src) <|> sig.resultType dst).getD ""
        let tmp ← freshSlot ty
        emit t.toSite ["move",src,tmp]
        pure tmp
      else do
        let tmp ← freshWord
        expressionInto tmp
        pure tmp
      writes := writes.push (dst,tmp,moving)
      if ← accept ")" then break
      expect ","
  expect ";"
  for (dst,tmp,moving) in writes do
    emit site (if moving then ["move",tmp,dst] else ["set",dst,tmp])
  emit site ["return",arm.text]

mutual
  private partial def statement : Compile Unit := do
    let t ← peek
    let next := (← peekAt 1).text
    if next == ":" then
      let n ← name; expect ":"
      emit n.toSite [n.text ++ ":"]
    else if next == ":=" || next == "=" then
      let n ← name; discard take
      let dst ← if next == ":=" then declare n "word" else resolve n.text
      expressionInto dst
      expect ";"
    else if next == "[" || (next == "." && (← peekAt 3).text == "[") then
      store
    else if t.text == "return" && next != "(" then
      discard take; returns t.toSite
    else if t.text == "goto" && next != "(" then
      discard take; let n ← name; expect ";"; emit t.toSite ["jump",n.text]
    else if t.text == "guard" then guardEdges
    else if t.text == "let" && next != "(" then localPlaces
    else if t.text == "{" then block
    else if !(← structured? block) then operation

  private partial def contents : Compile Unit := do
    expect "{"
    while !(← accept "}") do
      if (← peek).text == "<eof>" then problem (← peek) "expected }"
      statement

  private partial def block : Compile Unit := withScope contents
end

/-- All operation semantics, slot lifetimes and entry/exit obligations are
    checked by ordinary Core admission after this structured body is lowered. -/
def lower (path : String) (file : Option String) (signature : Source.Signature)
    (tokens : Array Token) : Except String (Array Source.Line) := do
  let formals := signature.formals
  let scope := Std.HashSet.ofList (formals.map (·.name))
  let types := Std.HashMap.ofList (formals.filterMap fun f => f.type.map fun ty => (f.name,ty))
  let reserved := tokens.foldl (fun occupied t => occupied.insert (symbolText t)) scope
  let start := tokens[0]!.toSite
  let run : Compile Unit := do contents; expect "<eof>"
  let (_,s) ← Pass.finish run {cursor := {path,tokens,placeNames := scope},signature,file,types,scope,reserved}
  if s.locals.isEmpty then return s.lines
  return #[⟨start.line,"locals" :: s.locals.toList,file,start.column⟩] ++ s.lines

end Vive.Surface.Frame
