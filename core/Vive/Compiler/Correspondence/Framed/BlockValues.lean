-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Cases
import Vive.Compiler.Correspondence.Framed.Returns

/-! Interpret a value match in its enclosing scope. An exit uses the
    declared frame. A binding receives one place shared by all arms. -/
namespace Vive.Compiler.Correspondence.Framed

open Surface (Site Token)

def yieldValue (site : Site) (values : Phrase) : Read Unit := do
  let some target := (← get).blockValue? | throw "yield outside a value block"
  if values.map (·.val.text) == ["fail"] then return ← decline site
  let ctx ← syntaxContext
  match target with
  | .exit ok =>
    let head : Part := if ok then ⟨site.token "return", by simp [Site.token]⟩
      else ⟨site.token "fail", by simp [Site.token]⟩
    let .returnValues _ es ← liftM (Statement.parse ctx (head :: values)) | throw "expected exit values"
    logicalExit site ok es
  | .slot place? join keep =>
    let e ← liftM (values.read ctx Surface.Frame.resultOperand)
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

def matched (site : Site) (subject : Phrase) (arms : List Arm) : Read Unit := do
  let ts := subject.tokens.toArray
  let some i := (ts.findIdx? (·.text == "match")).filter (Surface.Frame.Logical.Layout.Line.valueSource ts)
    | return ← dispatch site subject arms
  let cases := dispatch ts[i]!.toSite (subject.drop (i+1)) arms true
  let previous := (← get).blockValue?
  if i == 1 then
    if ts[0]!.text == "yield" then return ← cases
    modify fun s => {s with blockValue? := some (.exit (ts[0]!.text == "return"))}
    cases
  else
    let (key,ty,fresh) ← liftM (Phrase.read (← syntaxContext) (subject.take i) destination)
    let dst? ← if fresh then ty.mapM (fun ty => do temporary ((← read).calls.nominals.annotation ty))
      else some <$> writablePlace key.text
    let join ← label
    modify fun s => {s with blockValue? := some (.slot dst? join (markOf s.scope.closing))}
    cases
    mark site join
    if fresh then
      let some (.slot (some dst) ..) := (← get).blockValue? | throw "missing match result"
      nameLocal key.text dst
  modify fun s => {s with blockValue? := previous}

end Vive.Compiler.Correspondence.Framed
