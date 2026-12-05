-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Bitmap
import Vive.Compiler.Correspondence.Framed.Values

/-! A match first captures its subject. Word arms are tested in source
    order, with an optional bitmap for literal misses. Byte arms are
    grouped by decoded length. A variant binds its selected payload
    inside the lexical scope of its arm. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site Expr Token Parse)

structure Arm where
  pattern : Phrase
  body : Read Unit

def Arm.wild (a : Arm) := a.pattern.map (·.val.text) == ["_"]

private def alternativesOf : Phrase → Core.Result (List Part)
  | [k] => .ok [k]
  | k :: bar :: tail => do
    unless bar.val.text == "|" do throw "expected a literal alternative"
    return k :: (← alternativesOf tail)
  | [] => .error "missing match key"

private def Arm.target (a : Arm) (site : Site) (done_ : String) : Read String := do
  let enter ← label
  mark site enter
  scopedBody a.body
  goto site done_
  return enter

private def words (site : Site) (subject skip : String) (arm : Arm) : Read Unit := do
  let ps := arm.pattern
  let ctx ← syntaxContext
  let keys ← if ps[1]?.any (·.val.text == "|") then do
    let tokens ← liftM (alternativesOf ps)
    tokens.mapM fun token => do word (← liftM (Phrase.read ctx [token] Surface.expression))
  else do pure [← word (← liftM (ps.read ctx Surface.expression))]
  let enter ← label
  let some last := keys.getLast? | throw "missing match key"
  for key in keys.dropLast do
    let next ← label
    effect site "eq" [subject, key] (.branch enter next)
    mark site next
  effect site "eq" [subject, last] (.otherwise skip)
  mark site enter

private def literals (ctx : SyntaxContext) (a : Arm) : Option (List Nat) := do
  if a.wild then return []
  let keys ← (alternativesOf a.pattern).toOption
  keys.mapM fun k => do
    match ← (Phrase.read ctx [k] Surface.expression).toOption with
    | .literal _ n => some n
    | .boolean _ b => some (if b then 1 else 0)
    | _ => none

/-- The prefilter executes before the first arm. Its temporary places
    follow those of the arm bodies in the procedure's typed frame. -/
private def prefilter (site : Site) (subject first otherwise_ : String) (arms : List Arm) :
    Read (List String) := do
  if arms.length ≤ 5 then return []
  let some groups := arms.mapM (literals (← syntaxContext)) | return []
  let ns := groups.flatten
  let some base := bitmapBase? ns (arms.length-1) | return []
  let idx ← if base == 0 then pure subject else do
    let i ← label
    effect site "sub" [i, subject, toString base]
    pure i
  let bit ← label
  effect site "lt" [idx, "64"] (.otherwise otherwise_)
  effect site "shr" [bit, toString (bitmap ns base), idx]
  effect site "and" [bit, bit, "1"]
  effect site "eq" [bit, "0"] (.branch otherwise_ first)
  return if base == 0 then [bit] else [idx, bit]

private def wordCases (site : Site) (subject : Expr) (arms : List Arm) : Read Unit := do
  let x ← temporary
  discard <| valueInto subject x
  let first ← label
  let fallback ← label
  let done_ ← label
  let temps ← prefilter site x first fallback arms
  mark site first
  for arm in arms do
    let skip ← label
    if arm.wild then mark site fallback
    else words site x skip arm
    scopedBody arm.body
    goto site done_
    mark site skip
  for place in temps do discard <| slot place "word"
  mark site done_

private def lengthGuard (site : Site) (n fail : String) (lengths : List Nat) : Read Unit := do
  let lo :: _ :: _ := lengths | return
  let delta ← temporary
  effect site "sub" [delta, n, toString lo]
  effect site "le" [delta, toString (lengths.getLast! - lo)] (.otherwise fail)

private def byteCases (site : Site) (subject : String) (arms : List Arm) : Read Unit := do
  let dispatch ← label
  let done_ ← label
  goto site dispatch
  let mut default_ := none
  let mut groups : Std.HashMap Nat (Array (Token × String)) := {}
  for arm in arms do
    let target ← arm.target site done_
    if arm.wild then default_ := some target
    else
      for k in (← liftM (alternativesOf arm.pattern)) do
        let bytes ← liftM (Core.ByteLiterals.decode k.val.text)
        let next := (groups.getD bytes.size #[]).push (k.val, target)
        groups := groups.insert bytes.size next
  let some fallback := default_ | throw "missing default byte case"
  let lens := groups.keys.mergeSort (· ≤ ·)
  mark site dispatch
  let n ← temporary
  let equal ← temporary
  effect site "bytes.len" [n, subject]
  lengthGuard site n fallback lens
  for width in lens do
    let next ← label
    effect site "eq" [n, toString width] (.otherwise next)
    for (token, target) in groups.getD width #[] do
      effect site "bytes.equal" [equal, subject, token.text]
      effect site "eq" [equal, "0"] (.otherwise target)
    goto site fallback
    mark site next
  goto site fallback
  mark site done_

private def payload : Parse (String × List String) := do
  let tag := Surface.Frame.symbolText (← Surface.take)
  if (← Surface.peek).text != "(" then return (tag, [])
  return (tag, ← Surface.Frame.parseArguments)

private def variantArm (site : Site) (ty : String) (shared : Bool) (arm : Arm) (done_ : String) :
    Read (List String) := nested do
  let (tag, bindings) ← liftM (arm.pattern.read (← syntaxContext) payload)
  let shapes := (← read).source.environment.shapes
  let fields ← liftM (shapes.fields ty (some tag))
  unless fields.length = bindings.length do throw "wrong variant payload length"
  let target ← label
  mark site target
  let args ← (fields.zip bindings).mapM fun ((_, field), key) => do
    let t := shapes.caseType ty shared field
    if key != "_" then return ← introduce key t
    let dst ← temporary t
    effect site "drop" [dst]
    return dst
  scopedBody arm.body
  goto site done_
  return tag :: args ++ ["->", target]

private def variantCases (site : Site) (x ty : String) (shared : Bool) (arms : List Arm) : Read Unit := do
  let done_ ← label
  let entry := (← get).program.commands.size
  effect site "match" [x]
  let cases ← arms.mapM fun arm => variantArm site ty shared arm done_
  let header := Command.effect "match" (x :: List.intercalate ["|"] cases) .next
  modify fun s => {s with program := {s.program with commands := s.program.commands.set! entry (site, header)}}
  mark site done_

def dispatch (site : Site) (subject : Phrase) (arms : List Arm) : Read Unit := do
  let expr ← liftM (subject.read (← syntaxContext) Surface.expression)
  if let .name t := expr then
    let key ← name t.text
    if let some ty ← typeOf key then
      if let some (record, shared) := (← read).source.environment.shapes.variant? ty then
        return ← variantCases site key record shared arms
      if ty == "bytes" || ty == "mutbytes" then return ← byteCases site key arms
  wordCases site expr arms

end Vive.Compiler.Correspondence.Framed
