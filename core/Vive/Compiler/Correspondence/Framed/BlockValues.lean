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

private def closeYield (keep : Nat) : Read Unit := do
  let s ← get
  let some join := s.blockValue?.bind (·.join?) | return ← closeTo keep
  if join.homes.isEmpty then return ← closeTo keep
  join.close keep s.scope.closing (fun step => effect step.site step.words.head! step.words.tail) fun site dst owner => do
    let i := (← get).program.commands.size
    append site (.position (← newPosition))
    modify fun st => {st with blockValue? := st.blockValue?.map (Surface.Frame.BlockValue.afterYield i site dst (some owner))}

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
  | .slots names places join keep inferred =>
    let destinations ← if names.size > 1 then do
        let es ← liftM (values.read (← syntaxContext) (tupleOperands names.toList))
        let slots ← if places.isEmpty then nested do
            let here := markOf (← get).scope.closing
            let slots ← tuple names.toList true es [] true
            closeYield here
            return slots
          else tuple names.toList false es places.toList inferred.isSome
        pure slots.toArray
      else do
        let e ← liftM (values.read (← syntaxContext) Surface.Frame.resultOperand)
        let dst ← if let some dst := places[0]?.join then
            if inferred.isSome then yieldSlot dst e else pure dst
          else temporary (← initialHint e true)
        discard <| yieldOperand (some dst) e (valueInto e dst) (fun _ => dst)
        pure #[dst]
    modify fun s => {s with blockValue? := s.blockValue?.map (Surface.Frame.BlockValue.yielded destinations)}
    closeYield keep
    goto site join.label

private def intoSlots (site : Site) (cases : Read Unit) (names : Array Token) (places : Array (Option String))
    (fresh : Bool) : Read Unit := do
  let previous := (← get).blockValue?
  let reads : Option Surface.Frame.YieldReads := if places.isEmpty then some {} else none
  let join ← label
  modify fun s => {s with blockValue? := some (.slots names places {label := join} (markOf s.scope.closing) reads)}
  cases
  mark site join
  let result := (← get).blockValue?
  modify fun s => {s with blockValue? := previous}
  for slot in ← liftM (Surface.Frame.BlockValue.owners result) do register site ["drop",slot]
  if let some reads := result.bind (·.reads?) then
    for (point,dst) in reads.copies do
      let (op,args) := point.action dst
      let update := fun (rows : CommandRows) =>
        {rows with commands := rows.commands.set! point.offset (point.site,.effect op args .next)}
      modify fun s => if let some n := point.handler? then {s with handlers := s.handlers.modify n update}
        else {s with program.toCommandRows := update s.program.toCommandRows}
  if fresh then
    let some (.slots _ slots ..) := result | throw "missing match result"
    if slots.isEmpty then throw "missing match result"
    for n in names, slot in slots do nameLocal n.text slot.get!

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
  if i > 2 then
    if let .ok (names,fresh) := Phrase.read parser (subject.take i) Surface.Frame.tupleHead then
      if names.size > 1 then
        let places ← if fresh then pure #[] else names.mapM tuplePlace
        return ← intoSlots site cases names places fresh
  if ts[i-1]!.text == "=" && (i > 2 || parser.fieldNames[ts[0]!.text]?.any (·.projected)) then
    let head := subject.take (i+1)
    match h : Statement.parse parser head with
    | .error e => throw e
    | .ok stmt =>
      let some w := WrittenStore.ofStatement parser head stmt h | throw "missing match destination"
      return ← write site w (some fun dst => intoSlots site cases #[] #[some dst] false)
  let (key,rest,ty,fresh) ← liftM (Phrase.read parser (subject.take i) Surface.Frame.matchDestination)
  unless fresh do return ← intoSlots site cases #[key] #[some (← writablePlace key.text)] false
  if let some raw := ty then
    let ty ← localType raw
    let dst ← temporary ty
    intoSlots site cases #[key] #[some dst] true
    shareInitial key dst ty rest
  else intoSlots site cases #[key] #[] true

end Vive.Compiler.Correspondence.Framed
