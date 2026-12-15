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

private def alternativesOf (item : Parse α) : Parse (List α) := do
  let first ← item
  let rest ← Surface.Parser.manyWhile (·.text == "|") (Surface.take *> item)
  return first :: rest.toList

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
    (mode : Surface.Frame.MatchKey) (arm : Arm) : Core.Result (List Expr) := do
  if arm.wild then return []
  let labels ← arm.pattern.read ctx (alternativesOf (Surface.Frame.matchKeyExpression family))
  labels.mapM fun e => do
    if let some n ← mode.literal? e then return .literal (e.site.token (toString n)) n
    return e

private def encodeKey (bias : UInt64) (site : Site) (dst src : String) : Read Unit := do
  effect site "int.bits" [dst,src]
  if bias != 0 then effect site "add" [dst,dst,toString bias]

private def keyWord (subject : String) (mode : Surface.Frame.MatchKey) (e : Expr) : Read String := do
  let typed := fun ty => do
    let slot ← temporary ty
    discard <| valueInto e slot
    pure slot
  match mode with
  | .word => word e
  | .boolean =>
    if let .boolean _ b := e then return if b then "1" else "0"
    (term e).toInput.conditionInput
  | .encoded ty _ bias =>
    if e matches .literal .. then return ← word e
    let slot ← typed ty
    let bits ← temporary
    encodeKey bias e.site bits slot
    return bits
  | .generic ty =>
    let slot ← typed ty
    let test ← temporary "bool"
    effect e.site "int.eq" [test,subject,slot]
    boolWord e.site test

private def words (site : Site) (subject skip : String) (mode : Surface.Frame.MatchKey)
    (exprs : List Expr) : Read Unit := do
  let pattern := if mode matches .generic _ then "1" else subject
  let enter ← label
  let some last := exprs.getLast? | throw "missing match key"
  for e in exprs.dropLast do
    let key ← keyWord subject mode e
    let next ← label
    effect site "eq" [pattern, key] (.branch enter next)
    mark site next
  let key ← keyWord subject mode last
  effect site "eq" [pattern, key] (.otherwise skip)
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

private def wordCases (site : Site) (subject : Expr) (family : Option Surface.Token)
    (mode : Surface.Frame.MatchKey) (arms : List Arm) (total : Bool) : Read Unit := do
  let x ← temporary mode.captureType
  if let .encoded ty _ bias := mode then
    let v ← (term subject).toInput.readAs none (some ty)
    encodeKey bias subject.site x v
  else discard <| valueInto subject x
  let first ← label
  let fallback ← label
  let done_ ← label
  let names ← family.mapM fun name => do
    let some group := (← read).source.environment.codes.groupAt? name | throw "unknown code family"
    return (name.text,group)
  let ctx ← syntaxContext
  let labels ← liftM (arms.mapM (armKeys ctx names mode))
  -- The second distinct Boolean literal covers the remaining value.
  let closed := (mode matches .boolean) && (match labels.getLast? with
    | some [.boolean _ b] => labels.any (fun | [.boolean _ v] => b != v | _ => false)
    | _ => false)
  let labels := if closed then labels.dropLast ++ [[]] else labels
  let full := closed || arms.any Arm.wild
  if total && !full then throw "incomplete match value"
  let otherwise_ := if full then fallback else done_
  let values := if full then arms.reverse.mapM Arm.result else none
  let temps ← if mode matches .generic _ then pure []
    else prefilter site x first otherwise_ labels values
  mark site first
  let mut joins := !full
  for (arm,keys) in arms.zip labels do
    let skip ← label
    if keys.isEmpty then mark site fallback
    else words site x skip mode keys
    scopedBody arm.body
    let more ← joinArm site done_
    joins := joins || more
    unless keys.isEmpty do mark site skip
  for place in temps do discard <| slot place "word"
  if joins then mark site done_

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
      let labels ← liftM (arm.pattern.read (← syntaxContext) (alternativesOf Surface.take))
      for k in labels do
        let bytes ← liftM (Core.ByteLiterals.decode k.text)
        let next := (groups.getD bytes.size #[]).push (k, target)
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

private def payload : Parse (String × List Token) := do
  let tag := Surface.Frame.symbolText (← Surface.take)
  if (← Surface.peek).text != "(" then return (tag, [])
  return (tag, (← Surface.Parser.parens patternLabel).toList)

private def variantArm (site : Site) (v : Surface.Frame.VariantShape) (arm : Arm) (done_ : String) :
    Read (List String × Bool) := nested do
  let (tag, bindings) ← liftM (arm.pattern.read (← syntaxContext) payload)
  let shapes := (← read).source.environment.shapes
  let fields ← liftM (v.fields tag)
  let bindings ← liftM (fieldNames (← read).calls bindings (fields.map Prod.fst))
  unless fields.length = bindings.length do throw "wrong variant payload length"
  let target ← label
  mark site target
  let args ← (fields.zip bindings).mapM fun ((_, field), key) => do
    let t := shapes.caseType v.value v.shared field
    let some key := key | temporary t
    if key != "_" then return ← introduce key t
    let dst ← temporary t
    effect site "drop" [dst]
    return dst
  scopedBody arm.body
  return (tag :: args ++ ["->", target], ← joinArm site done_)

private def variantCases (site : Site) (x : String) (v : Surface.Frame.VariantShape) (arms : List Arm) : Read Unit := do
  let done_ ← label
  let entry := (← get).program.commands.size
  unless v.shared do request x .take
  effect site "match" [x]
  let cases ← arms.mapM fun arm => variantArm site v arm done_
  let header := Command.effect "match" (Core.Syntax.Variants.matchArgs x (cases.map Prod.fst)) .next
  modify fun s => {s with program := {s.program with commands := s.program.commands.set! entry (site, header)}}
  if cases.any Prod.snd then mark site done_

private def matchFrame (e : Expr) (edge? : Option Core.Check.Continuation := none)
    (cuts : WorkerCaptures := {}) : Read (Callee × Arguments × CallFrame × WorkerCaptures) := do
  let .call t args := e | throw "expected a call in an exit match"
  let some c ← callee? t args[0]? | throw "missing matched signature"
  let given ← c.writtenInputs (args.toList.map term)
  if let some edge := edge? then
    if ← c.selectsResident given then
      let (inputs,frame,plan) ← c.prepareResident given none none edge?
      plan.grant frame.signature edge
      return (c,inputs,frame,cuts)
  let declared := (← get).newlyDeclared
  let (inputs,next) ← if edge?.isNone then c.taskInputs given cuts
    else do pure ((← c.evaluate given (separate := true)).val,cuts)
  let frame ← CallFrame.prepare c.target.toSite c.signature inputs.row none none declared
  if let some edge := edge? then c.directCall c.target.toSite inputs frame edge
  return (c,inputs,frame,next)

private def bindExit (site : Site) (frame : CallFrame) (tag : String) (keys : List Token) : Read Unit := do
  let fields := if tag == "ok" then frame.signature.successResults else frame.signature.failureResults
  let names ← liftM (fieldNames (← read).calls keys (fields.map (·.name)))
  unless names.length == fields.length do throw "wrong exit payload length"
  for (key,field) in names.zip fields do
    let some key := key | continue
    let slot := frame.slot field
    if key == "_" then effect site "drop" [slot] else nameLocal key slot

private def exitTags : Parse (List (String × List Token)) := do
  let left ← payload
  if ← Surface.accept "," then return [left, ← payload]
  return [left]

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
  let frames ← if parallel then do
      let .binary op lhs rhs := selector | throw "expected two workers"
      unless op.text == "|" do throw "expected worker separator"
      let place := (← get).scope.names.place
      let fields (e : Expr) : Array (Surface.Frame.WorkerField NamedInput) :=
        if let .call _ raw := e then Surface.Frame.WorkerField.edits place raw else #[]
      let (a,first,l,cuts) ← matchFrame lhs none {fields := fields lhs ++ fields rhs}
      let left ← workerSlots a.target.toSite a.target.text l.signature l.row first.windows
      let (b,second,r,_) ← first.preparing (matchFrame rhs none cuts)
      let right ← workerSlots b.target.toSite b.target.text r.signature r.row second.windows
      let jobs ← parallelWorkers a.target.toSite ⟨left,some (first,l)⟩ ⟨right,some (second,r)⟩
      effect site "parallel" (jobs ++ ["->"] ++ targets)
      pure [(l,first),(r,second)]
    else do
      let (_,inputs,frame,_) ← matchFrame selector (some (.branch targets[0]! targets[1]!))
      pure [(frame,inputs)]
  let done_ ← label
  let mut joins := false
  for (arm,(tags,target)) in arms.zip bindings do
    mark site target
    scopedBody do
      let unstarted := tags matches [("unstarted",[])]
      if unstarted then
        for (_,inputs) in frames.reverse do releaseInputs inputs.untilEntry true
      else
        let exits := frames.zip tags
        let pending ← exits.mapM fun ((frame,inputs),(tag,_)) => frame.remaining inputs (tag == "ok")
        for steps in pending.reverse do releaseInputs steps
        for ((frame,_),(tag,names)) in exits do bindExit site frame tag names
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
    if Surface.Frame.placeWord next.val.text && ["try","parallel"].contains marker.val.text then
      return ← exitCases site rest arms (marker.val.text == "parallel")
  let (expr,family) ← liftM (subject.read (← syntaxContext) matchSubject)
  let input ← (term expr).toInput.typeHint true
  let ty := Surface.Frame.unanchored input
  if ty == "bytes" || ty == "mutbytes" then return ← byteCases site (← word expr) arms
  if let some v := (← read).source.environment.shapes.variant? input then
    return ← variantCases site (← word expr) v arms
  let env ← read
  let mode := env.source.environment.shapes.matchKey ty env.calls.storageType?
  wordCases site expr family mode arms total

end Vive.Compiler.Correspondence.Framed
