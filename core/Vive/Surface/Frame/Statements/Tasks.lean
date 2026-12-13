-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Expressions.Lower

/-! A scope prepares one frame per worker, then composes binary joined
    calls. The continuation sees the joined results in lexical bindings. -/
namespace Vive.Surface.Frame.Tasks
open Expressions

private structure Arm where
  target : String
  slots : List (Source.Formal × String)
  joined : Bool := false
  deriving Inhabited

private def Arm.results (a : Arm) := a.slots.filter (!·.1.live)

private def Arm.call (a : Arm) :=
  a.target :: (a.slots.map (·.1.name) ++ if a.joined then ["denied"] else [])

private def helper (site : Site) (entry : List Source.Formal) (body : List (List String)) :
    Compile String := do
  let s ← get
  let line := fun words => ({number := site.line,content := .text words,file := s.file,column := site.column} : Source.Line)
  let outputs := (entry.filter (!·.live)).map (·.name)
  let frame := {entry := entry.map .slot,ok := ⟨true,outputs⟩,err := ⟨true,[]⟩ : Source.Signature}
  let worker := s.workerName .task (toString s.helpers.size)
  let decl := Source.Declaration.worker (line []) worker.declaration frame (body.map line).toArray
  modify fun st => {st with helpers := st.helpers.push decl}
  return worker.target

private structure Job where
  names : Array Token
  call : ResolvedCall

private def job? (mode : String) : Compile (Option Job) := do
  let s ← get
  let (names, cursor) := match tupleHead s.cursor with
    | .ok (ns,true) c => (ns,c)
    | _ => (#[],s.cursor)
  unless cursor.tokens[cursor.pos]?.any (·.text == mode) &&
      !cursor.tokens[cursor.pos+1]?.any (·.text == "(") do return none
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

private def prepare (i : Nat) (job : Job) : Compile Arm := do
  let p ← evaluator.prepareCall job.call none
  let (target,frame) ← p.workerFrame job.call.target
  let key := fun j : Nat => s!"p{i}_{j}"
  let names := Std.HashMap.ofList (frame.mapIdx fun j (f,_) => (f.name, key j))
  let slots := frame.mapIdx fun j (f,x) =>
    let ty := f.type.map fun t => reanchor t (fun n => names.getD n n)
    ({f with name := key j, type := ty},x)
  return ⟨target,slots,false⟩

private def denialFlag : Source.Formal :=
  {name := "denied",type := some "word",live := true,mode := .edit}

/-- A right arm starts on a child thread. The left arm starts subsequent
    children in order and runs the foreground. Only a launch denial sets
    the flag. Any worker refusal takes precedence over an inner denial. -/
private def join (site : Site) (left right : Arm) : Compile Arm := do
  let slots := right.slots ++ left.slots
  let drop := fun (a : Arm) => a.results.map fun (f,_) => ["drop",f.name]
  let gate := ["parallel"] ++ left.call ++ ["|"] ++ right.call ++
    ["->","both","left_only","right_only","refused","unstarted"]
  let target ← helper site (slots.map Prod.fst ++ [denialFlag]) <|
    [gate,["both:"],["return","ok"],["right_only:"]] ++ drop right ++
    [["return","err"],["left_only:"]] ++ drop left ++
    [["refused:"],["set","denied","0"],["return","err"],
     ["unstarted:"],["set","denied","1"],["return","err"]]
  return ⟨target,slots,true⟩

private structure Window where
  name : String
  root : String
  first : String
  width : String
  writable : Bool
  deriving Inhabited

private def window? (slot : Source.Formal × String) : Option Window := do
  let [root,tail] := slot.2.splitOn "[" | none
  let [first,width] := (tail.dropRight 1).splitOn "," | none
  return ⟨slot.1.name,root,first,width,slot.1.mode == .edit⟩

/-- Snapshot a cut before a later argument can change it. Earlier
    windows that shared the cut must still share its captured slot. -/
private def prepareJobs (jobs : Array Job) : Compile (Array Arm) := do
  let mut arms := #[]
  for job in jobs do
    let args := job.call.args
    if args.any mayEdit then
      let site := job.call.target.toSite
      let windows := arms.toList.flatMap fun (a : Arm) => a.slots.filterMap window?
      let cuts := windows.flatMap fun w => [w.first,w.width]
      let mut saved : Std.HashMap String String := {}
      for cut in cuts.eraseDups do
        if cut.toNat?.isNone && (← args.anyM (editsStorage false (.name (site.token cut)))) then
          let slot ← freshWord
          emit site ["set",slot,cut]
          saved := saved.insert cut slot
      let rename := fun n => saved.getD n n
      let hold := fun slot => match window? slot with
        | none => slot
        | some w => (slot.1,s!"{w.root}[{rename w.first},{rename w.width}]")
      arms := arms.map fun a => {a with slots := a.slots.map hold}
    arms := arms.push (← prepare arms.size job)
  return arms

/-- Core can split a dynamic prefix and suffix at one shared cut. To
    split more windows, lend a prefix up to the next cut, then split that
    prefix in the next frame. All window checks precede the first launch. -/
private def splitPrefix (site : Site) (arm : Arm) (a b c : Window) : Compile Arm := do
  let cut := b.name ++ "_cut"
  let width := b.name ++ "_width"
  let inner := arm.slots.map fun (f,_) =>
    if f.name == a.name then s!"{a.name}[0,{cut}]"
    else if f.name == b.name then s!"{a.name}[{cut},{width}]"
    else f.name
  let word := fun n => ({name := n,type := some "word",live := true} : Source.Formal)
  let slots := arm.slots.flatMap fun (f,x) =>
    if f.name == a.name then
      [({f with mode := .edit,type := some "mutbytes"},s!"{a.root}[0,{c.first}]")]
    else if f.name == b.name then [(word cut,b.first),(word width,b.width)]
    else [(f,x)]
  let body := [["call",arm.target] ++ inner ++ ["denied","?"],["return","ok"]]
  return ⟨← helper site (slots.map Prod.fst ++ [denialFlag]) body,slots,true⟩

private def splitWindows (site : Site) (arm : Arm) : Compile Arm := do
  let windows := arm.slots.filterMap window?
  let roots := (windows.filter (·.writable)).map (·.root) |>.eraseDups
  let mut result := arm
  for root in roots do
    let ws := (windows.filter (·.root == root)).toArray
    if ws.size < 3 || ws.all (fun w => w.first.toNat?.isSome && w.width.toNat?.isSome) then continue
    let ws := if ws[0]!.first == "0" then ws else ws.reverse
    let a := ws[0]!
    if a.first != "0" || a.width != ws[1]!.first then continue
    for i in [1:ws.size-1] do
      result ← splitPrefix site result a ws[i]! ws[i+1]!
  return result

/-- An immutable byte descriptor can be repeated directly. For a shared
    span or typed slice, give each additional reader its own checked loan. -/
private def actuals (site : Site) (arm : Arm) : Compile (List String) := do
  let calls := (← get).calls
  let mut seen : Std.HashSet String := {}
  let mut args := #[]
  for (f,x) in arm.slots do
    let mut arg := x
    if seen.contains x && f.live && f.mode != .edit then
      let ty := f.type.getD "word"
      match calls.storageType? ty with
      | some .span => arg ← openWholeView site x ty "span.open" "span.len"
      | some (.slice _) => arg ← openWholeView site x ty "slice.open" "slice.len"
      | some (.view false _) => arg ← openWholeView site x ty
      | _ => pure ()
    seen := seen.insert x
    args := args.push arg
  return args.toList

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
  nameLocal binding key false
  let obs : Observation := ⟨ticket,arm.results.map Prod.snd⟩
  modify fun s => {s with observations := s.observations.insert key obs}

def await (t : Token) : Compile Unit := do
  discard take
  let obs ← observation t (.name (← name))
  expect ";"
  for slot in ← consumeObservation obs t do emit t.toSite ["drop",slot]

def scope (head : Token) (statement block : Compile Unit) : Compile Unit := do
  discard take
  expect "{"
  let site := head.toSite
  let failed ← freshLabel
  let done_ ← freshLabel
  let denied ← freshWord
  scopedBody do
    let mut jobs := #[]
    repeat
      let some child ← job? "spawn" | break
      jobs := jobs.push child
    if jobs.isEmpty then problem head "scope must begin with 'name := spawn worker(inputs)?'"
    let front ← job? "foreground"
    let arms ← prepareJobs (jobs ++ front.toArray)
    let children := jobs.zip arms
    let initial : Arm ← match arms[jobs.size]? with
      | some arm => pure arm
      | none => do pure ⟨← helper site [] [["return","ok"]],[],false⟩
    let mut left := initial
    for (child,right) in children.reverse do left ← join child.call.target.toSite left right
    left ← splitWindows site left
    emit site ["set",denied,"0"]
    emitCall site left.target ((← actuals site left) ++ [denied]) (.otherwise failed)
    let ty ← ticketType site
    for (child,arm) in children do observe child.names[0]! arm ty
    if let some job := front then
      unless job.names.size == initial.results.length do
        problem job.call.target s!"bind {initial.results.length} foreground results"
      for n in job.names, (_,result) in initial.results do nameLocal n result false
    while !(← accept "}") do statement
  if ← fallsThrough then jump site done_
  mark site failed
  if ← accept "else" then
    let refused ← freshLabel
    emit site ["eq",denied,"1","else",refused]
    block
    if ← fallsThrough then jump site done_
    mark site refused
  emitFailure site
  mark site done_

end Vive.Surface.Frame.Tasks
