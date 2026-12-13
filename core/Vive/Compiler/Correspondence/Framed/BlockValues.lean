-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Cases
import Vive.Compiler.Correspondence.Framed.Statements

/-! Interpret a value match in its enclosing scope. An exit uses the
    declared frame. A binding receives one place shared by all arms. -/
namespace Vive.Compiler.Correspondence.Framed

open Surface (Site Token)

private def exitValue (site : Site) (ok local_ : Bool) (values : Phrase) : Read Unit := do
  let head : Part := if ok then ⟨site.token "return", by simp [Site.token]⟩
    else ⟨site.token "fail", by simp [Site.token]⟩
  let ctx ← if local_ then syntaxContext else authoredContext
  match ← liftM (Statement.parse ctx (head :: values)) with
  | .returnValues _ es => logicalExit site ok es
  | .leave _ es => authoredExit site ok es
  | _ => throw "expected exit values"

def yieldValue (site : Site) (values : Phrase) : Read Unit := do
  let some target := (← get).blockValue? | throw "yield outside a value block"
  if values.head?.any (·.val.text == "fail") then
    if target matches .resident then return ← exitValue site false true values.tail
    return ← decline site
  match target with
  | .resident =>
    let editor? := (← get).editor?
    exitValue site true true values
    modify fun s => {s with editor? := editor?.map (·.yielded s.editor?)}
  | .exit ok => exitValue site ok false values
  | .slot place? join keep =>
    let e ← liftM (values.read (← syntaxContext) Surface.Frame.resultOperand)
    let dst ← match place? with
      | some p => pure p
      | none => do
        let p ← temporary (← (term e).toInput.typeHint true)
        modify fun s => {s with blockValue? := some (.slot (some p) join keep)}
        pure p
    discard <| valueInto e dst
    closeTo keep
    goto site join

private def destination : Surface.Parse (Token × Option String × Bool) := do
  let token ← Surface.Frame.parseName
  let ty ← Surface.Frame.localAnnotation
  let fresh ← Surface.accept ":="
  unless fresh do Surface.expect "="
  return (token,ty,fresh)

private def intoSlot (site : Site) (cases : Read Unit) (dst? : Option String) : Read (Option String) := do
  let previous := (← get).blockValue?
  let join ← label
  modify fun s => {s with blockValue? := some (.slot dst? join (markOf s.scope.closing))}
  cases
  mark site join
  let result := (← get).blockValue?
  modify fun s => {s with blockValue? := previous}
  let some (.slot place? ..) := result | return none
  return place?

def matched (site : Site) (subject : Phrase) (arms : List Arm) : Read Unit := do
  let ts := subject.tokens.toArray
  let some i := Surface.Frame.Logical.Layout.Line.valueIndex? ts | return ← dispatch site subject arms
  let cases := dispatch ts[i]!.toSite (subject.drop (i+1)) arms true
  if i == 1 then
    if ts[0]!.text == "yield" then return ← cases
    let previous := (← get).blockValue?
    modify fun s => {s with blockValue? := some (.exit (ts[0]!.text == "return"))}
    cases
    modify fun s => {s with blockValue? := previous}
    return
  let parser ← syntaxContext
  if ts[i-1]!.text == "=" && (i > 2 || parser.fieldNames[ts[0]!.text]?.any (·.projected)) then
    let head := subject.take (i+1)
    match h : Statement.parse parser head with
    | .error e => throw e
    | .ok stmt =>
      let some w := WrittenStore.ofStatement parser head stmt h | throw "missing match destination"
      return ← write site w (some fun dst => discard <| intoSlot site cases (some dst))
  let (key,ty,fresh) ← liftM (Phrase.read parser (subject.take i) destination)
  let dst? ← if fresh then ty.mapM (fun ty => do temporary ((← read).calls.nominals.annotation ty))
    else some <$> writablePlace key.text
  let result ← intoSlot site cases dst?
  if fresh then
    let some dst := result | throw "missing match result"
    nameLocal key.text dst

end Vive.Compiler.Correspondence.Framed
