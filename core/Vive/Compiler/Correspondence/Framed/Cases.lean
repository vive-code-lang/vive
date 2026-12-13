-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Bitmap
import Vive.Compiler.Correspondence.Framed.Joins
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
  result : Option (List Nat)

def Arm.wild (a : Arm) := a.pattern.map (·.val.text) == ["_"]

private def alternativesOf : Phrase → Core.Result (List Part)
  | [k] => .ok [k]
  | k :: bar :: tail => do
    unless bar.val.text == "|" do throw "expected a literal alternative"
    return k :: (← alternativesOf tail)
  | [] => .error "missing match key"

private def joinArm (site : Site) (done_ : String) : Read Bool := do
  let joins ← fallsThrough
  if joins then goto site done_
  return joins

private def Arm.target (a : Arm) (site : Site) (done_ : String) : Read (String × Bool) := do
  let enter ← label
  mark site enter
  scopedBody a.body
  return (enter, ← joinArm site done_)

/-- The family names the arm labels. Resolve each key once for the
    literal prefilter and the ordered comparisons. -/
private def armKeys (ctx : SyntaxContext) (family : Option (String × Surface.Frame.CodeGroup))
    (arm : Arm) : Core.Result (List Expr) := do
  if arm.wild then return []
  let ps := arm.pattern
  let labels ← if ps[1]?.any (·.val.text == "|") then do
    pure ((← alternativesOf ps).map fun key => [key])
  else pure [ps]
  labels.mapM fun (phrase : Phrase) => do
    if let (some (name,group), [token]) := (family,phrase) then
      if Identifier.valid token.val.text then
        return Expr.literal token.val (← group.value name token.val.text)
    phrase.read ctx Surface.Frame.valueExpression

private def words (site : Site) (subject skip : String) (exprs : List Expr) : Read Unit := do
  let keys ← exprs.mapM word
  let enter ← label
  let some last := keys.getLast? | throw "missing match key"
  for key in keys.dropLast do
    let next ← label
    effect site "eq" [subject, key] (.branch enter next)
    mark site next
  effect site "eq" [subject, last] (.otherwise skip)
  mark site enter

private def literal? : Expr → Option Nat
  | .literal _ n => some n
  | .boolean _ b => some (if b then 1 else 0)
  | _ => none

/-- The prefilter executes before the first arm. Its temporary places
    follow those of the arm bodies in the procedure's typed frame. -/
private def prefilter (site : Site) (subject first otherwise_ : String) (arms : List (List Expr))
    (results : Option (List (List Nat))) : Read (List String) := do
  let count := arms.countP (!·.isEmpty)
  if count ≤ 4 then return []
  let some ns := arms.flatten.mapM literal? | return []
  let some ⟨(base,win),_⟩ := certifiedWindow? ns count results | return []
  let idx ← if base == 0 then pure subject else do
    let i ← label
    effect site "sub" [i, subject, toString base]
    pure i
  match win with
  | .dense width =>
    effect site "lt" [idx, toString width] (.branch first otherwise_)
    return if base == 0 then [] else [idx]
  | .sparse bits =>
    let bit ← label
    effect site "lt" [idx, "64"] (.otherwise otherwise_)
    effect site "shr" [bit, toString bits, idx]
    effect site "and" [bit, bit, "1"]
    effect site "eq" [bit, "0"] (.branch otherwise_ first)
    return if base == 0 then [bit] else [idx, bit]

private def wordCases (site : Site) (subject : Expr) (family : Option Surface.Token) (arms : List Arm) : Read Unit := do
  let x ← temporary
  discard <| valueInto subject x
  let first ← label
  let fallback ← label
  let done_ ← label
  let names ← family.mapM fun name => do
    let some group := (← read).source.environment.codes.groupAt? name | throw "unknown code family"
    return (name.text,group)
  let ctx ← syntaxContext
  let labels ← liftM (arms.mapM (armKeys ctx names))
  let otherwise_ := if arms.any Arm.wild then fallback else done_
  let values := if arms.any Arm.wild then arms.reverse.mapM Arm.result else none
  let temps ← prefilter site x first otherwise_ labels values
  mark site first
  let mut joins := !arms.any Arm.wild
  for (arm,keys) in arms.zip labels do
    let skip ← label
    if arm.wild then mark site fallback
    else words site x skip keys
    scopedBody arm.body
    let more ← joinArm site done_
    joins := joins || more
    unless arm.wild do mark site skip
  for place in temps do discard <| slot place "word"
  if joins then mark site done_

private def booleanCases (site : Site) (expr : Expr) (arms : List Arm) : Read Unit := do
  let x ← temporary
  discard <| valueInto expr x
  let routes ← arms.mapM fun arm => do pure (arm, ← label)
  let target := fun value : String =>
    (routes.find? fun (arm,_) => arm.wild || arm.pattern.map (·.val.text) == [value]).map Prod.snd
  let some yes := target "true" | throw "missing true arm"
  let some no := target "false" | throw "missing false arm"
  effect site "eq" [x, "0"] (.branch no yes)
  for (arm,enter) in routes do
    mark site enter
    scopedBody arm.body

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
  let mut joins := false
  let mut groups : Std.HashMap Nat (Array (Token × String)) := {}
  for arm in arms do
    let (target,more) ← arm.target site done_
    joins := joins || more
    if arm.wild then default_ := some target
    else
      for k in (← liftM (alternativesOf arm.pattern)) do
        let bytes ← liftM (Core.ByteLiterals.decode k.val.text)
        let next := (groups.getD bytes.size #[]).push (k.val, target)
        groups := groups.insert bytes.size next
  let fallback := default_.getD done_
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
  if joins || default_.isNone then mark site done_

private def payload : Parse (String × List String) := do
  let tag := Surface.Frame.symbolText (← Surface.take)
  if (← Surface.peek).text != "(" then return (tag, [])
  return (tag, ← Surface.Frame.parseArguments)

private def variantArm (site : Site) (ty : String) (shared : Bool) (arm : Arm) (done_ : String) :
    Read (List String × Bool) := nested do
  let (tag, bindings) ← liftM (arm.pattern.read (← syntaxContext) payload)
  let shapes := (← read).source.environment.shapes
  let fields ← liftM (shapes.fields ty (some tag))
  let bindings ← liftM (forwarded bindings (fields.map Prod.fst) id)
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
  return (tag :: args ++ ["->", target], ← joinArm site done_)

private def variantCases (site : Site) (x ty : String) (shared : Bool) (arms : List Arm) : Read Unit := do
  let done_ ← label
  let entry := (← get).program.commands.size
  effect site "match" [x]
  let cases ← arms.mapM fun arm => variantArm site ty shared arm done_
  let header := Command.effect "match" (x :: List.intercalate ["|"] (cases.map Prod.fst)) .next
  modify fun s => {s with program := {s.program with commands := s.program.commands.set! entry (site, header)}}
  if cases.any Prod.snd then mark site done_

private def matchFrame (e : Expr) (edge? : Option Core.Check.Continuation := none)
    (cuts : Windows.Saved := {}) : Read (Callee × Arguments × CallFrame × Windows.Saved) := do
  let .call t args := e | throw "expected a call in an exit match"
  let some c ← callee? t args[0]? | throw "missing matched signature"
  let given ← c.writtenInputs (args.toList.map term)
  if let some edge := edge? then
    if ← c.selectsResident given then
      let (inputs,frame,plan) ← c.prepareResident given none none edge?
      plan.dispatch edge
      return (c,inputs,frame,cuts)
  let declared := (← get).newlyDeclared
  let (inputs,next) ← if edge?.isNone then c.taskInputs given cuts
    else do pure ((← c.evaluate given (separate := true)).val,cuts)
  let frame ← CallFrame.prepare c.target.toSite c.signature inputs.row none none declared
  if let some edge := edge? then c.directCall c.target.toSite inputs frame edge
  return (c,inputs,frame,next)

private def bindExit (site : Site) (frame : CallFrame) (tag : String) (keys : List String) : Read Unit := do
  let fields := if tag == "ok" then frame.signature.successResults else frame.signature.failureResults
  let names ← liftM (forwarded keys (fields.map (·.name)) id)
  unless names.length == fields.length do throw "wrong exit payload length"
  for (key,field) in names.zip fields do
    let slot := frame.slot field
    if key == "_" then effect site "drop" [slot] else nameLocal key slot false

private def exitTags : Parse (List (String × List String)) := do
  let left ← payload
  if ← Surface.accept "," then return [left, ← payload]
  return [left]

/-- Replace only granted input slots. Scalar snapshots and the closure's
    hidden slots already carry the values read at worker preparation. -/
private def granted (frame : CallFrame) (worker : List String) (inputs : Array NamedInput) : List String := Id.run do
  let mut slots := worker.toArray
  for (f,i) in frame.signature.frame.formals.zipIdx do
    if let some x := inputs.find? (·.formal == f.name) then
      if x.slot != x.actual then slots := slots.set! (i+1) x.slot
  return slots.toList

/-- Find the authored arm for each Core continuation independently of
    the order in which the arms appear in the source. -/
private def exitCases (site : Site) (subject : Phrase) (arms : List Arm) (parallel : Bool) : Read Unit := do
  let ctx ← syntaxContext
  let bindings ← arms.mapM fun a => do
    let tags ← liftM (a.pattern.read ctx exitTags)
    return (tags, ← label)
  let exits := if parallel then [["ok","ok"],["ok","err"],["err","ok"],["err","err"],["unstarted"]] else [["ok"],["err"]]
  unless bindings.length == exits.length do throw "incorrect number of exit arms"
  let targets ← exits.mapM fun key => do
    let some (_,target) := bindings.find? (fun (tags,_) => tags.map Prod.fst == key)
      | throw "missing exit arm"
    pure target
  let selector ← liftM (subject.read ctx Surface.Frame.valueExpression)
  let (frames,captures) ← if parallel then do
      let .binary op lhs rhs := selector | throw "expected two workers"
      unless op.text == "|" do throw "expected worker separator"
      let (a,first,l,cuts) ← matchFrame lhs
      let left ← workerSlots a.target.toSite a.target.text l.signature l.row
      let (b,second,r,_) ← first.preparing (matchFrame rhs none cuts)
      let right ← workerSlots b.target.toSite b.target.text r.signature r.row
      let inputs := first.inputs ++ second.inputs
      let (left,right) ← if inputs.any (·.bounds?.isSome) then do
        let roles := l.signature.inputs ++ r.signature.inputs
        let loans ← first.preparing (second.preparing (lend a.target.toSite roles inputs.toArray #[]))
        let size := first.inputs.length
        pure (granted l left (loans.extract 0 size), granted r right (loans.extract size loans.size))
      else pure (left,right)
      effect site "parallel" (left ++ ["|"] ++ right ++ ["->"] ++ targets)
      pure ([l,r],second.untilEntry ++ first.untilEntry)
    else do
      let (_,inputs,frame,_) ← matchFrame selector (some (.branch targets[0]! targets[1]!))
      pure ([frame],inputs.untilEntry)
  let done_ ← label
  let mut joins := false
  for (arm,(tags,target)) in arms.zip bindings do
    mark site target
    nested do
      let unstarted := tags == [("unstarted",[])]
      releaseInputs captures unstarted
      unless unstarted do
        for (frame,(tag,names)) in frames.zip tags do bindExit site frame tag names
      scopedBody arm.body
    let more ← joinArm site done_
    joins := joins || more
  if joins then mark site done_

private def matchSubject : Parse (Expr × Option Surface.Token) := do
  let expr ← Surface.Frame.valueExpression
  if ← Surface.accept "as" then return (expr,some (← Surface.reference))
  return (expr,none)

def dispatch (site : Site) (subject : Phrase) (arms : List Arm) (total := false) : Read Unit := do
  if arms.isEmpty then throw "expected a match arm"
  if let marker :: rest@(next :: _) := subject then
    if Surface.Frame.placeName next.val.text && ["try","parallel"].contains marker.val.text then
      return ← exitCases site rest arms (marker.val.text == "parallel")
  let (expr,family) ← liftM (subject.read (← syntaxContext) matchSubject)
  let ty := Surface.Frame.unanchored (← (term expr).toInput.typeHint true)
  if ty == "bytes" || ty == "mutbytes" then return ← byteCases site (← word expr) arms
  if let some (record, shared) := (← read).source.environment.shapes.variant? ty then
    return ← variantCases site (← word expr) record shared arms
  if total && family.isNone && (← read).source.environment.shapes.boolean ty then
    return ← booleanCases site expr arms
  wordCases site expr family arms

end Vive.Compiler.Correspondence.Framed
