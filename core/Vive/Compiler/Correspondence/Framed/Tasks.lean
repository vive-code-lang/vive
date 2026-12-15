-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Forms
import Vive.Compiler.Correspondence.Framed.Joins
import Vive.Surface.Frame.Statements.Tasks

/-! Read worker arguments in lexical order. Each gate has its own
    interpreted signature and five continuations. Formal numbering
    and the grouping of window cuts are shared layout rules. -/
namespace Vive.Compiler.Correspondence.Framed.Tasks
open Surface (Site Token)
open Surface.Frame.Tasks (Arm denialFlag workerPrefix)

private def header? (row : Phrase) : Option (List Token × Bool × Phrase) := do
  let at_ := ((row.findIdx? (·.val.text == ":=")).map (· + 1)).getD 0
  let marker ← row[at_]?
  let call := row.drop (at_ + 1)
  guard (workerPrefix marker.val (← call.head?).val fun _ =>
    {path := "", tokens := (Phrase.tokens call).toArray.push (marker.val.toSite.token "<eof>"), pos := 1})
  let keys := (Phrase.tokens (row.take (at_-1))).filterMap fun t =>
    if t.text == "," then none else some t.unquoted
  return (keys,marker.val.text == "spawn",call)

def jobs : List Flow → List Phrase × List Flow
  | .atom row :: rest =>
    match header? row with
    | some (_,true,_) => let (more,tail) := jobs rest; (row :: more,tail)
    | some (_,false,_) => ([row],rest)
    | none => ([],.atom row :: rest)
  | rest => ([],rest)

private structure Job where
  keys : List Token
  spawn : Bool
  target : Token
  args : Array Surface.Expr

private def launch (row : Phrase) : Read Job := do
  let some (keys,spawn,words) := header? row | throw "missing scoped worker"
  let .propagate _ (.call t raw) ← liftM (words.read (← syntaxContext) Surface.Frame.valueExpression)
    | throw "expected a checked scoped call"
  return ⟨keys,spawn,t,raw⟩

private def prepare (job : Job) (ordinal : Nat) (prior : WorkerCaptures) :
    Read (List Token × Bool × Site × Arm × WorkerCaptures) := do
  let ⟨keys,spawn,t,raw⟩ := job
  let some c ← callee? t raw[0]? | throw "missing scoped worker signature"
  let site := c.target.toSite
  let declared := (← get).newlyDeclared
  let given ← c.writtenInputs (raw.toList.map term)
  let (inputs,next) ← c.taskInputs given prior
  modify fun s => {s with scope.rescue.closing := inputs.untilEntry ++ s.scope.rescue.closing}
  let frame ← CallFrame.prepare site c.signature inputs.row none none declared
  let (target,slots) ← workerFrame site c.target.text frame.signature frame.row
  let windows : List (String × Surface.Frame.Sibling.Window) := inputs.inputs.filterMap fun x => do
    let grant ← x.grant?
    guard grant.opened?.isNone
    let (a,n) ← grant.bounds?
    let (i,k) ← grant.extent?
    return (x.formal,⟨i.saved,k.saved,.window (.name (site.token x.actual)) site a.expr n.expr⟩)
  return (keys,spawn,site,Arm.worker ordinal target slots (Std.HashMap.ofList windows),next)

private def create (site : Site) (entry : List Source.Formal) (body : List Command) : Read String := do
  let state ← get
  let worker := (← read).workerName .task (toString state.helperCount)
  let outputs := (entry.filter (!·.live)).map (·.name)
  let frame : Source.Signature := {entry := entry.map Surface.Frame.relaySlot,ok := ⟨true,outputs⟩,err := ⟨true,[]⟩}
  let code : Program := {
    origin := .siblings site frame, scopePath := state.program.scopePath
    commands := body.toArray.map (site,·)}
  modify fun s => {s with helperCount := state.helperCount+1,workers := s.workers.push (worker.declaration,code)}
  return worker.target

/-- A right-side refusal overrides any launch denial reported on the
    left. An unstarted gate sets the denial flag without issuing results. -/
private def gate (site : Site) (left child : Arm) (peer denial : Bool) : Read Arm := do
  let slots := child.slots ++ left.slots
  let drop := fun (arm : Arm) => arm.results.map fun (f,_) => Command.effect "drop" [f.name] .next
  let joined := left.call denial ++ ["|"] ++ child.call denial ++ ["->","ok","left","right","neither","denied"]
  let refusal := if peer then drop child ++ [.finish false] else []
  let body := [Command.effect "parallel" joined .next,.label "right"] ++ refusal ++
    [.label "ok",.finish true,.label "left"] ++ drop left ++
    if denial then [.label "neither",.effect "set" ["denied","0"] .next,.finish false,
                    .label "denied",.effect "set" ["denied","1"] .next,.finish false]
    else [.label "neither",.label "denied",.finish false]
  let flag := if denial then [denialFlag] else []
  return ⟨← create site (slots.map Prod.fst ++ flag) body,slots,true,child.windows ++ left.windows⟩

private def ticketType : Read String := do
  let ctx ← read
  let mut suffix := "observation"
  for _ in [:ctx.calls.typeOrigins.size+1] do
    unless ctx.calls.typeOrigins.contains (ctx.workerName .task suffix).stem do break
    suffix := suffix ++ "_"
  return (← internAs .task suffix suffix).1.stem

private def issue (ty : String) (key : Token) (arm : Arm) : Read Unit := do
  let ticket ← temporary ty
  let task : Surface.Frame.Observation := ⟨ticket,arm.results.map Prod.snd⟩
  effect key.toSite "pack" [ticket]
  nameLocal key.text ticket
  modify fun s => {s with scope := {s.scope with observations := s.scope.observations.insert ticket task}}

def group (site : Site) (rows : List Phrase) (body : Read Unit) (denial : Option (Read Unit)) : Read Unit := do
  let failed ← label
  let done_ ← label
  let handler? ← denial.mapM fun branch => do pure (← temporary,branch)
  scopedBody do
    let outer := (← get).scope.rescue.closing
    let mut children := []
    let mut foreground := none
    let launches ← rows.mapM launch
    let fields := launches.toArray.flatMap fun job => job.args.filterMap Surface.Frame.WorkerField.edit?
    let mut cuts : WorkerCaptures := {fields}
    for (row,index) in launches.zipIdx do
      let (keys,spawn,origin,arm,next) ← prepare row index cuts
      cuts := next
      if spawn then
        let [key] := keys | throw "expected one observation"
        children := (key,origin,arm) :: children
      else foreground := some (keys,arm)
    if children.isEmpty then throw "expected a child call"
    let start : Arm ← match foreground with
      | some (_,arm) => pure arm
      | none => do pure ⟨← create site [] [.finish true],[],false,[]⟩
    let dispatch ← children.foldlM
      (fun left (_,origin,child) => gate origin left child (foreground.isSome || left.joined) denial.isSome) start
    let captures := (← get).scope.rescue.closing.takeWhile (·.id != markOf outer)
    let refused ← (Rescue.mk (some failed) captures).route
    let args ← dispatch.actuals (← read).calls typeOf (workerReader site) fun slots cuts =>
      issueArguments site slots cuts .scope
    if let some (flag,_) := handler? then effect site "set" [flag,"0"]
    effect site "call" (dispatch.target :: args ++ (handler?.map Prod.fst).toList) (.otherwise refused)
    releaseInputs captures
    modify fun s => {s with scope.rescue.closing := outer}
    let ty ← ticketType
    for (key,_,arm) in children.reverse do issue ty key arm
    if let some (keys,arm) := foreground then
      unless keys.length == arm.results.length do throw "foreground result arity"
      for (key,(_,src)) in keys.zip arm.results do nameLocal key.text src
    body
  let mut joins ← fallsThrough
  if joins then goto site done_
  mark site failed
  if let some (flag,rejected) := handler? then
    let worker ← label
    effect site "eq" [flag,"1"] (.otherwise worker)
    scopedBody rejected
    if ← fallsThrough then
      joins := true
      goto site done_
    mark site worker
  decline site
  if joins then mark site done_

end Vive.Compiler.Correspondence.Framed.Tasks
