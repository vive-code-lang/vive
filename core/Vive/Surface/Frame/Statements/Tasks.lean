-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Expressions.Lower

/-! A scope with launches prepares one frame per worker, then composes binary joined
    calls. The continuation sees the joined results in lexical bindings. -/
namespace Vive.Surface.Frame.Tasks
open Expressions

structure Window extends Sibling.Window where
  name : String
  root : String
  edit? : Option String
  deriving Inhabited

structure Arm where
  target : String
  slots : List (Source.Formal × String)
  joined : Bool := false
  windows : List Window := []
  deriving Inhabited

def Arm.results (a : Arm) := a.slots.filter (!·.1.live)

def Arm.call (a : Arm) :=
  workerCut a.target (a.slots.map (·.1.name) ++ if a.joined then ["denied"] else [])

private def helper (site : Site) (entry : List Source.Formal) (body : List (List String)) :
    Compile String := do
  let s ← get
  let line := fun words => ({number := site.line,content := .text words,file := s.file,column := site.column} : Source.Line)
  let outputs := (entry.filter (!·.live)).map (·.name)
  let frame := {entry := entry.map relaySlot,ok := ⟨true,outputs⟩,err := ⟨true,[]⟩ : Source.Signature}
  let worker := s.workerName .task (toString s.helpers.size)
  let decl := Source.Declaration.worker (line []) worker.declaration frame (body.map line).toArray
  modify fun st => {st with helpers := st.helpers.push decl}
  return worker.target

private structure Job where
  names : Array Token
  call : ResolvedCall

/-- A launch names its worker. A bare `foreground` can also be
    a place, even on the left of `in` or in an assignment. -/
@[inline] def workerPrefix (marker worker : Token) (rest : Unit → Cursor) :=
  ["spawn","foreground"].contains marker.text &&
    (Lexer.letter (Lexer.byteAt worker.text 0) || worker.text.front == '`' || privateName worker.text) &&
    !(worker.text == "in" && (Parser.membership worker (.name marker) (rest ()) matches .ok ..))

private def jobHead? (source : Cursor) : Option (Array Token × Cursor) := do
  let (names,c) := match tupleHead source with
    | .ok (ns,true) c => (ns,c)
    | _ => (#[],source)
  let marker ← c.tokens[c.pos]?
  guard (workerPrefix marker (← c.tokens[c.pos+1]?) fun _ => {c with pos := c.pos+2})
  return (names,c)

private def job? (mode : String) : Compile (Option Job) := do
  let some (names,cursor) := jobHead? (← get).cursor | return none
  unless cursor.tokens[cursor.pos]!.text == mode do return none
  modify fun st => {st with cursor}
  let op ← take
  if mode == "spawn" && names.size != 1 then problem op "bind one observation per child"
  let .propagate _ expr ← syntaxP valueExpression
    | problem op "a scoped worker needs a call followed by '?'"
  expect ";"
  let some call ← expressionCall? expr false | problem op "expected a worker call"
  let c := call.callee
  unless c.logical && c.failureResults.isEmpty && !c.inputs.any (fun f => c.mode f == .take) do
    problem op "scope needs retained inputs and no refusal payload. Use match parallel for separate outcomes"
  return some ⟨names,call⟩

/-- Give every argument a unique name in a combined worker frame. -/
def Arm.worker (i : Nat) (target : String) (frame : List (Source.Formal × String))
    (ranges : Extents) : Arm := Id.run do
  let key := fun j : Nat => s!"p{i}_{j}"
  let names := Thunk.mk fun _ => Std.HashMap.ofList (frame.mapIdx fun j (f,_) => (f.name,key j))
  let mut slots := #[]
  let mut windows := #[]
  for (f,x) in frame do
    let ty := f.type.map fun t => reanchor t (fun n => names.get.getD n n)
    let dest := {f with name := key slots.size,type := ty}
    let w := ranges[f.name]?
    slots := slots.push (dest,w.elim x (·.actual x))
    if let some v := w then
      windows := windows.push ⟨v,dest.name,x,if f.mode == .edit then ty else none⟩
  return ⟨target,slots.toList,false,windows.toList⟩

/-- Pass the shared window captures through the ordinary call binder.
    Each worker gets private formal names in the combined physical frame. -/
private def prepareJobs (jobs : Array Job) : Compile (Array Arm) := do
  let mut arms := #[]
  let mut cuts : WorkerCaptures := {fields := jobs.flatMap fun job => job.call.args.filterMap WorkerField.edit?}
  for job in jobs do
    let p ← evaluator.prepareCall job.call none (captures? := some cuts)
    cuts := p.captures
    let ((target,frame),windows) ← p.workerFrame job.call.target
    arms := arms.push (Arm.worker arms.size target frame windows)
  return arms

def denialFlag : Source.Formal :=
  {name := "denied",type := some "word",live := true,mode := .edit}

/-- A right arm starts on a child thread. The left arm starts subsequent
    children in order and runs the foreground. Only a launch denial sets
    the flag. Any worker refusal takes precedence over an inner denial. -/
private def join (site : Site) (left right : Arm) (peer : Bool) : Compile Arm := do
  let slots := right.slots ++ left.slots
  let drop := fun (a : Arm) => a.results.map fun (f,_) => ["drop",f.name]
  let gate := ["parallel"] ++ left.call ++ ["|"] ++ right.call ++
    ["->","both","left_only","right_only","refused","unstarted"]
  -- Without a foreground the innermost left worker only returns ok.
  let peerFailure := if peer then drop right ++ [["return","err"]] else []
  let target ← helper site (slots.map Prod.fst ++ [denialFlag]) <|
    [gate,["right_only:"]] ++ peerFailure ++ [["both:"],["return","ok"],["left_only:"]] ++ drop left ++
    [["refused:"],["set","denied","0"],["return","err"],
     ["unstarted:"],["set","denied","1"],["return","err"]]
  return ⟨target,slots,true,right.windows ++ left.windows⟩

/-- Core can split a dynamic prefix and suffix at one shared cut. To
    split more windows, lend a prefix up to the next cut, then split that
    prefix in the next frame. All window checks precede the first launch. -/
private def splitPrefix (arm : Arm) (ty : String) (front next : List Window) (c : Window) :
    List (Source.Formal × String) × List String := Id.run do
  let b := next.head!
  -- With no leading window, lend the first interval inside a prefix
  -- ending at the next cut. No worker receives the skipped bytes.
  let a := front.headD b
  let cut := b.name ++ "_cut"
  let word := fun n => ({name := n,type := some "word",live := true} : Source.Formal)
  let mut slots := #[]
  let mut inner := #[]
  for (f,x) in arm.slots do
    if f.name == a.name then
      slots := slots.push ({f with mode := .edit,type := some ty},s!"{a.root}[0,{c.start}]")
    if front.any (·.name == f.name) then
      inner := inner.push s!"{a.name}[0,{cut}]"
    else if let some w := next.find? (·.name == f.name) then
      let width := w.name ++ "_width"
      if w.name == b.name then slots := slots.push (word cut,b.start)
      slots := slots.push (word width,w.count)
      inner := inner.push s!"{a.name}[{cut},{width}]"
    else
      slots := slots.push (f,x)
      inner := inner.push f.name
  return (slots.toList, (inner.push "denied").toList)

/-- Readers at the same cut can have different lengths. A leading
    prefix bounds their group when the endpoints do not form a chain. -/
private def order? (ws : List Window) : Option (Array (List Window)) := do
  let ws := if ws.head!.start == "0" then ws else ws.reverse
  let cuts := (ws.splitBy fun a b => a.edit?.isNone && b.edit?.isNone && a.start == b.start).toArray
  guard (cuts.size > 1)
  let initial := cuts[0]!.head!.start == "0" && cuts[0]!.all (·.count == cuts[1]!.head!.start)
  if initial && cuts.size ≤ 3 then return cuts
  let ranges : Option (List (Expr × Expr)) := cuts.toList.mapM (fun g => Sibling.bounds? g.head!.term)
  if let some order := ranges.bind (Sibling.sequence? false) then
    return order.toArray.map (cuts[·]!)
  guard initial
  return cuts

def splitWindows [Monad m] (arm : Arm) (calls : Callables) (typeOf : String → m (Option String))
    (wrap : List Source.Formal → String → List String → m String) : m Arm := do
  let windows := arm.windows
  let mut roots : Std.HashSet String := {}
  let mut result := arm
  for w in windows do
    let some ty := w.edit? | continue
    if roots.contains w.root then continue
    roots := roots.insert w.root
    let ws := windows.filter (·.root == w.root)
    if ws.length < 2 || ws.all (fun r => r.start.toNat?.isSome && r.count.toNat?.isSome) then continue
    let some cuts := order? ws | continue
    let initial := cuts[0]!.head!.start == "0"
    let front := cuts[0]!
    if initial && front.any (·.count != cuts[1]!.head!.start) then continue
    if initial && cuts.size == 2 then continue
    let ty ← if let some format@(.packedBytes ..) := calls.storageType? ty then do
        let parent := (← typeOf w.root).bind calls.storageType?
        pure (calls.spelling (Sibling.carrier parent format))
      else pure ty
    for i in [initial.toNat:cuts.size-1] do
      let (slots,inner) := splitPrefix result ty (if i == 0 then [] else front) cuts[i]! cuts[i+1]!.head!
      let target ← wrap (slots.map Prod.fst ++ [denialFlag]) result.target inner
      result := ⟨target,slots,true,[]⟩
  return result

/-- A scope lends repeated references and slices inside the arm. -/
def Arm.actuals [Monad m] (arm : Arm) (calls : Callables)
    (typeOf : String → m (Option String)) (lend : String → String → Option String → m String) : m (List String) := do
  return (← calls.workerReaders arm.slots (arm.slots.map Prod.snd).toArray none typeOf lend).toList

private def ticketType (site : Site) : Compile String := do
  let st ← get
  let mut suffix := "observation"
  while st.calls.typeOrigins.contains (st.workerName .task suffix).stem do suffix := suffix ++ "_"
  let worker ← internWorker .task suffix fun n st =>
    pure {header := ⟨site.line,.text ["private","record",n.stem],st.file,site.column⟩}
  return worker.stem

private def observe (binding : Token) (arm : Arm) (ty : String) : Compile Unit := do
  let ticket ← freshSlot ty
  emit binding.toSite ["pack",ticket]
  -- Only await resolves this key. It has no physical storage to lend or
  -- transfer as an ordinary operand, even when it shadows another place.
  let key := "#await_" ++ ticket
  nameLocal binding key ticket
  let obs : Observation := ⟨ticket,arm.results.map Prod.snd⟩
  modify fun s => {s with observations := s.observations.insert key obs
                          slotLabels := (ticket,"await " ++ spellName binding.text) :: s.slotLabels}

def await (t : Token) : Compile Unit := do
  discard take
  let obs ← observation t (.name (← name))
  expect ";"
  for slot in ← consumeObservation obs t do emit t.toSite ["drop",slot]

def scope (head : Token) (statement block : Compile Unit) : Compile Unit := do
  discard take
  let c := (← get).cursor
  if (jobHead? {c with pos := c.pos+1}).isNone then
    block
    let next ← peek
    if next.text == "else" && (← peekAt 1).text == "<indent>" then
      problem next "a scope needs a spawn before a denial handler"
    return
  expect "<indent>"
  let site := head.toSite
  let failed ← freshLabel
  let done_ ← freshLabel
  let denied ← freshWord
  scopedBody do
    let mut jobs := #[]
    repeat
      let some child ← job? "spawn" | break
      jobs := jobs.push child
    if jobs.isEmpty then problem (← peek) "foreground needs a preceding spawn in this scope"
    let front ← job? "foreground"
    let enclosing := (← get).closing
    let keep := (← get).mark
    let arms ← prepareJobs (jobs ++ front.toArray)
    let children := jobs.zip arms
    let initial : Arm ← match arms[jobs.size]? with
      | some arm => pure arm
      | none => do pure ⟨← helper site [] [["return","ok"]],[],false,[]⟩
    let mut left := initial
    for (child,right) in children.reverse do
      left ← join child.call.target.toSite left right (front.isSome || left.joined)
    left ← splitWindows left (← get).calls placeType fun entry target args =>
      helper site entry [["call",target] ++ args ++ ["?"],["return","ok"]]
    emit site ["set",denied,"0"]
    let refused ← recoveryTarget ⟨failed,keep⟩
    let args ← left.actuals (← get).calls placeType (workerReader site)
    emitCall site left.target (args ++ [denied]) (.otherwise refused)
    if keep != (← get).mark then
      closeTo keep
      modify fun s => {s with closing := enclosing}
    let ty ← ticketType site
    for (child,arm) in children do observe child.names[0]! arm ty
    if let some job := front then
      unless job.names.size == initial.results.length do
        problem job.call.target s!"bind {initial.results.length} foreground results"
      for n in job.names, (_,result) in initial.results do nameLocal n result
    while !(← accept "<dedent>") do statement
  let mut joins ← fallsThrough
  if joins then jump site done_
  mark site failed
  if ← accept "else" then
    let refused ← freshLabel
    emit site ["eq",denied,"1","else",refused]
    block
    if ← fallsThrough then
      joins := true
      jump site done_
    mark site refused
  emitFailure site
  if joins then mark site done_

end Vive.Surface.Frame.Tasks
