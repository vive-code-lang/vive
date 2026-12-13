-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Statements.Match
import Vive.Surface.Frame.Statements.Bindings

/-! A value match borrows an exit or installs a destination and a join.
    Payload names cannot shadow the destination. A new binding becomes
    visible only after all arms have been elaborated. -/
namespace Vive.Surface.Frame.Statements

open Logical.Layout

def matchValueHead (c : Cursor) (binding : LocalHead) :=
  let op := if let .typed i := binding then i else c.pos+1
  Line.valueSource c.tokens (c.pos+1) || Line.valueSource c.tokens (op+1)

def yieldValue (t : Token) : Compile Unit := do
  let some target := (← get).blockValue? | problem t "yield requires a value block"
  if ← accept "fail" then
    if target matches .resident then return ← logicalExit (t.toSite.token "fail") true
    expect ";"
    return ← emitFailure t.toSite
  match target with
  | .resident => logicalExit (t.toSite.token "return") true
  | .exit ok => logicalExit (t.toSite.token (if ok then "return" else "fail"))
  | .slot place? join keep =>
    let value ← syntaxP resultOperand
    expect ";"
    let dst ← match place? with
      | some place => pure place
      | none => do
        let place ← freshSlot (← Expressions.bindingHint true value)
        modify fun s => {s with blockValue? := some (.slot (some place) join keep)}
        pure place
    expressionTo dst value
    closeTo keep
    Expressions.jump t.toSite join

private def selected (block : Compile Unit) : Compile Unit := do
  let opening ← peek
  block
  if ← fallsThrough then problem opening "a value arm must yield a value or transfer control"

def valueMatch (t : Token) (block : Compile Unit) : Compile Unit := do
  let previous := (← get).blockValue?
  if Line.word (← get).cursor.tokens ((← get).cursor.pos+1) "match" then
    discard take
    if t.text == "yield" then
      unless previous.isSome do problem t "yield requires a value block"
      return ← readMatch (← peek) (selected block) true
    modify fun s => {s with blockValue? := some (.exit (t.text == "return"))}
    readMatch (← peek) (selected block) true
  else
    let n ← name
    let ty ← syntaxP localAnnotation
    let bind ← accept ":="
    unless bind do expect "="
    let dst? ← if bind then ty.mapM (fun ty => do freshSlot ((← get).calls.nominals.annotation ty))
      else some <$> writablePlace n
    let join ← freshLabel
    modify fun s => {s with blockValue? := some (.slot dst? join s.mark)}
    readMatch (← peek) (selected block) true
    Expressions.mark t.toSite join
    if bind then
      let some (.slot (some dst) ..) := (← get).blockValue? |
        problem n "no yielded value establishes the type of this binding"
      nameLocal n dst
  modify fun s => {s with blockValue? := previous}

end Vive.Surface.Frame.Statements
