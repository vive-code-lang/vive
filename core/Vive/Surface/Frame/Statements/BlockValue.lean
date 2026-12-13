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
  | .slots names places join keep =>
    let destinations ← if names.size > 1 then do
        if places.isEmpty then withScope do
          tupleValues names true
          names.mapM fun n => resolveArgument n.text
        else
          tupleValues names false places
          pure places
      else do
        let value ← syntaxP resultOperand
        expect ";"
        let dst ← if places.isEmpty then freshSlot (← Expressions.bindingHint true value) else pure places[0]!
        expressionTo dst value
        pure #[dst]
    if places.isEmpty then
      modify fun s => {s with blockValue? := some (.slots names destinations join keep)}
    closeTo keep
    Expressions.jump t.toSite join

private def selected (block : Compile Unit) : Compile Unit := do
  let opening ← peek
  block
  if ← fallsThrough then problem opening "a value arm must yield a value or transfer control"

private def intoSlots (site : Site) (block : Compile Unit) (names : Array Token) (places : Array String)
    (fresh : Bool) : Compile Unit := do
  let previous := (← get).blockValue?
  let join ← freshLabel
  modify fun s => {s with blockValue? := some (.slots names places join s.mark)}
  readMatch (← peek) (selected block) true
  Expressions.mark site join
  let result := (← get).blockValue?
  modify fun s => {s with blockValue? := previous}
  if fresh then
    let some (.slots _ slots ..) := result | problem names[0]! "missing match result"
    if slots.isEmpty then problem names[0]! "no yielded value establishes the type of this binding"
    for n in names, slot in slots do nameLocal n slot

def storeMatch (site : Site) (block : Compile Unit) (place : String) : Compile Unit :=
  intoSlots site block #[] #[place] false

def tupleAssign (t : Token) (block : Compile Unit) : Compile Unit := do
  let (names,fresh) ← syntaxP tupleHead
  let c := (← get).cursor
  unless Line.valueSource c.tokens c.pos do return ← tupleValues names fresh
  let places ← if fresh then pure #[] else names.mapM (fun n => writablePlace n)
  intoSlots t.toSite block names places fresh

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
    let (n,rest,ty,fresh) ← syntaxP matchDestination
    unless fresh do return ← storeMatch t.toSite block (← writablePlace n)
    let ty := ty.map (← get).calls.nominals.annotation
    let place? ← ty.mapM freshSlot
    intoSlots t.toSite block #[n] place?.toArray true
    if let some t := ty then for sibling in rest do initialValue sibling t (.name n)

end Vive.Surface.Frame.Statements
