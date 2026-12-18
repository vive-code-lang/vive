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
  let refusal ← accept "fail"
  if refusal then
    if target matches .resident then return ← logicalExit (t.toSite.token "fail") true
    expect ";"
    return ← emitFailure t.toSite
  match target with
  | .resident =>
    let editor? := (← get).editor?
    logicalExit (t.toSite.token "return") true
    modify fun s => {s with editor? := editor?.map (·.yielded s.editor?)}
  | .exit ok => logicalExit (t.toSite.token (if ok then "return" else "fail"))
  | .slots names places join keep inferred =>
    let destinations ← if names.size > 1 then do
        if places.isEmpty then withScope do
          let here ← State.mark <$> get
          let slots ← tupleValues names true #[] true
          closeTo here
          return slots
        else tupleValues names false places inferred.isSome
      else do
        let value ← syntaxP resultOperand
        expect ";"
        let dst ← if let some dst := places[0]?.join then
            if inferred.isSome then yieldSlot dst value else pure dst
          else freshSlot (← initialHint value true)
        expressionTo dst value
        if inferred.isSome then afterYield value.site dst
        pure #[dst]
    let reads := (← get).blockValue?.bind (·.reads?)
    if places.isEmpty || places.contains none || reads.any (!·.values.isEmpty) then
      modify fun s => {s with blockValue? := some (.slots names (destinations.map some) join keep reads)}
    closeTo keep
    Expressions.jump t.toSite join

private def selected (block : Compile Unit) : Compile Unit := do
  let opening ← peek
  block
  if ← fallsThrough then problem opening "a value arm must yield a value or transfer control"

private def withTarget (target : BlockValue) (block : Compile Unit) : Compile (Option BlockValue) := do
  let outer := (← get).blockValue?
  modify fun s => {s with blockValue? := some target}
  readMatch (← peek) (selected block) true
  modifyGet fun s => (s.blockValue?, {s with blockValue? := outer})

private def intoSlots (site : Site) (block : Compile Unit) (names : Array Token) (places : Array (Option String))
    (fresh : Bool) : Compile Unit := do
  let reads : Option YieldReads := if places.isEmpty then some {} else none
  let join ← freshLabel
  let result ← withTarget (.slots names places join (← get).mark reads) block
  Expressions.mark site join
  if let some reads := result.bind (·.reads?) then
    for (point,dst) in reads.copies do
      modify fun s =>
        let copy := Source.Line.mk point.site.line ["dup",dst,point.loan] s.file point.site.column
        let insert := fun (rows : Std.HashMap Nat (Array Source.Line)) =>
          rows.insert point.offset (#[copy] ++ rows[point.offset]?.getD #[])
        if let some n := point.handler? then
          {s with handlers := s.handlers.modify n fun h => {h with guards := insert h.guards}}
        else {s with matchGuards := insert s.matchGuards}
  if fresh then
    let some (.slots _ slots ..) := result | problem names[0]! "missing match result"
    if slots.isEmpty then problem names[0]! "no yielded value establishes the type of this binding"
    for n in names, slot in slots do nameLocal n slot.get!

def storeMatch (site : Site) (block : Compile Unit) (place : String) : Compile Unit :=
  intoSlots site block #[] #[some place] false

def tupleAssign (t : Token) (block : Compile Unit) : Compile Unit := do
  let (names,fresh) ← syntaxP tupleHead
  let c := (← get).cursor
  unless Line.valueSource c.tokens c.pos do return ← discard (tupleValues names fresh)
  let places ← if fresh then pure #[] else names.mapM tuplePlace
  intoSlots t.toSite block names places fresh

def valueMatch (t : Token) (block : Compile Unit) : Compile Unit := do
  if Line.word (← get).cursor.tokens ((← get).cursor.pos+1) "match" then
    syntaxP takeKeyword
    if t.text == "yield" then
      if (← get).blockValue?.isNone then problem t "yield requires a value block"
      return ← readMatch (← peek) (selected block) true
    discard <| withTarget (.exit (t.text == "return")) block
  else
    let (n,rest,ty,fresh) ← syntaxP matchDestination
    unless fresh do
      let dst ← writablePlace n
      return ← intoSlots t.toSite block #[n] #[some dst] false
    if let some raw := ty then
      let ty ← localType raw
      let dst ← freshSlot ty
      intoSlots t.toSite block #[n] #[some dst] true
      shareInitial n dst ty rest
    else intoSlots t.toSite block #[n] #[] true

end Vive.Surface.Frame.Statements
