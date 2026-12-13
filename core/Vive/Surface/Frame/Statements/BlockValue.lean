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
  | .resident =>
    let editor? := (← get).editor?
    logicalExit (t.toSite.token "return") true
    modify fun s => {s with editor? := editor?.map (·.yielded s.editor?)}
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

private def intoSlot (site : Site) (block : Compile Unit) (place? : Option String) : Compile (Option String) := do
  let previous := (← get).blockValue?
  let join ← freshLabel
  modify fun s => {s with blockValue? := some (.slot place? join s.mark)}
  readMatch (← peek) (selected block) true
  Expressions.mark site join
  let result := (← get).blockValue?
  modify fun s => {s with blockValue? := previous}
  let some (.slot dst? ..) := result | return none
  return dst?

def storeMatch (site : Site) (block : Compile Unit) (place : String) : Compile Unit :=
  discard <| intoSlot site block (some place)

def valueMatch (t : Token) (block : Compile Unit) : Compile Unit := do
  let previous := (← get).blockValue?
  if Line.word (← get).cursor.tokens ((← get).cursor.pos+1) "match" then
    discard take
    if t.text == "yield" then
      unless previous.isSome do problem t "yield requires a value block"
      return ← readMatch (← peek) (selected block) true
    modify fun s => {s with blockValue? := some (.exit (t.text == "return"))}
    readMatch (← peek) (selected block) true
    modify fun s => {s with blockValue? := previous}
  else
    let n ← name
    let ty ← syntaxP localAnnotation
    if ← accept "=" then return ← storeMatch t.toSite block (← writablePlace n)
    expect ":="
    let place? ← ty.mapM (fun ty => do freshSlot ((← get).calls.nominals.annotation ty))
    let some dst ← intoSlot t.toSite block place? |
      problem n "no yielded value establishes the type of this binding"
    nameLocal n dst

end Vive.Surface.Frame.Statements
