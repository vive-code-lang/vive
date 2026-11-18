-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Concurrency.Scope
import Vive.Surface.Lowering.Calls
import Vive.Surface.Lowering.Numeric

namespace Vive.Surface.Concurrency
open Lowering

private inductive Capture where
  | word (home : String) | bytes (root : String) | words (root : String)
  | mutableBytes (root first stop : String)
  deriving Inhabited

private def Capture.operand : Capture → String
  | .word s | .bytes s | .words s | .mutableBytes s _ _ => s

private structure Arm where
  worker : String
  inputs : Array Capture
  outputs : Array String
  deriving Inhabited

private def parallel (left right : Arm) (exits : List String) : List String :=
  ["parallel", left.worker] ++ (left.inputs.map Capture.operand ++ left.outputs).toList ++
  ["|", right.worker] ++ (right.inputs.map Capture.operand ++ right.outputs).toList ++ ["->"] ++ exits

private def arm (call : Expr) (eval : Expr → Emit Value) (worker : Token → Emit String) : Emit Arm := do
  let .call token args := call | problem call.site "S_UNSUPPORTED" "task worker must be an ordinary call"
  let mut inputs := #[]
  for arg in args do
    if let .window root _ first stop := arg then
      let base <- eval root
      unless base.kind == .mutableBytes do
        problem arg.site "S_VIEW" "partitioned task capture requires edit Bytes"
      let low <- eval first
      let high <- eval stop
      let lo <- slot
      let hi <- slot
      emit arg.site ["set",lo,low.operand]
      emit arg.site ["set",hi,high.operand]
      let count <- slot
      emit arg.site ["bytes.len",count,base.operand]
      emit arg.site ["le",lo,hi,"else",<- refusal]
      emit arg.site ["le",hi,count,"else",<- refusal]
      inputs := inputs.push (.mutableBytes base.operand lo hi)
      continue
    let value ← eval arg
    match value.kind with
    | .bytes => inputs := inputs.push (.bytes value.operand)
    | .words => inputs := inputs.push (.words value.operand)
    | .word | .boolean | .composite =>
      for operand in value.operands do
        let home ← slot
        emit arg.site ["set",home,operand]
        inputs := inputs.push (.word home)
    | _ => problem arg.site "S_UNSUPPORTED" "task capture needs a copyable value or a readonly view"
  let some ty ← typeOf? call | problem call.site "S_TYPE" "missing checked task result"
  let outputs ← (Array.range ((← read).types.width ty)).mapM fun _ => localSlot "?:word"
  return ⟨← worker token,inputs,outputs⟩

/-- Scope helper names come from the physical parent symbol; an imported
    Source name may contain dots. Reserve package/provider symbols as well as
    authored ones before selecting a helper. -/
private def helperName (role : String) : Emit String := do
  let c ← read
  let parent := if c.layout.name.isEmpty then c.name else c.layout.name
  let mut taken := c.physicalNames
  for d in (← get).helpers do
    if let some proc := d.procedure then taken := taken.insert proc.name
  let stem := parent ++ "_" ++ role
  let name := fun i => if i == 0 then stem else stem ++ "_" ++ toString i
  let mut i := 0
  while taken.contains (name i) do i := i+1
  return name i

private def helper (site : Site) (name : String) (inputs outputs : List String)
    (instructions : List (List String)) : Emit Unit := do
  let path := (← read).path
  let line := fun words => ({number := site.line, content := .text words, file := some path, column := site.column} : Source.Line)
  let signature := ["in"] ++ inputs ++ outputs.map (· ++ "?:word") ++ ["ok","="] ++ outputs ++ ["err","="]
  let frame ← liftM <| Source.Signature.parse signature
  addHelper {header := line (["private","proc",name] ++ signature), procedure := some ⟨name,frame,false⟩,
             body := (instructions.map line).toArray}

/-- A parallel arm publishes a complete Source value on success. A package
    procedure can instead put two Source constructors on separate Core exits.
    Decode that boundary with the same call lowering used in a normal body. -/
private def taskWorker (call : Expr) (a : Arm) : Emit String := do
  let .call name _ := call | return a.worker
  let c ← read
  let some layout := c.links[name.text]? | return a.worker
  if layout.exits.isNone then return a.worker
  let site := call.site
  let some ty ← typeOf? call | problem site "S_TYPE" "missing checked task result"
  let inputs := a.inputs.mapIdx fun i _ => s!"arg{i}"
  let formals := inputs.zipWith (fun n cap => n ++ match cap with
    | .word _ => ":word" | .bytes _ => ":bytes" | .words _ => ":span"
    | .mutableBytes .. => ":mutbytes") a.inputs
  let outputs := a.outputs.mapIdx fun i _ => s!"result{i}"
  let build : Emit Unit := do
    -- The separately checked worker has no inherited parent range facts.
    let signature := c.types.signatures[name.text]!
    let mut start := 0
    for ((_,argTy),group) in signature.params.zip layout.inputs do
      if (kindOf c.types argTy) matches .word | .boolean | .composite then
        Aggregate.guardValue guardScalar site argTy (inputs.extract start (start + group.size))
      start := start + group.size
    let value ← invoke site layout inputs ty
    for (dst,src) in outputs.zip value.operands do moveTo site dst src
    emit site ["return","ok"]
    if (← get).refusalUsed then
      mark site "_refused"
      emit site ["return","err"]
  let (_, b) ← liftM (Pass.finish (build.run {c with failure := none}) {})
  let instructions := (if b.locals.isEmpty then [] else [["locals"] ++ b.locals.toList]) ++ b.lines.toList.map (·.words)
  let symbol ← helperName "worker"
  helper site symbol formals.toList outputs.toList instructions
  return symbol

private structure SpanArm where
  normalized : Arm
  scalarActuals : Array String := #[]
  scalarFormals : Array String := #[]
  deriving Inhabited

private def spanArm (site : Site) (a : Arm) (side : String) : Emit SpanArm := do
  let mut inputs := #[]
  let mut actuals := #[]
  let mut formals := #[]
  for cap in a.inputs do
    match cap with
    | .words _ => inputs := inputs.push (.words side)
    | .word home =>
      let name := s!"{side}_in{actuals.size}"
      inputs := inputs.push (.word name)
      actuals := actuals.push home
      formals := formals.push name
    | .bytes _ | .mutableBytes .. => problem site "S_VIEW" "Words frames require one span and word captures per worker"
  return ⟨{a with inputs,outputs := (Array.range a.outputs.size).map fun i => s!"{side}_out{i}"},actuals,formals⟩

/-- Open two readonly loans in the parent frame. The dispatch procedure
    receives two distinct incoming spans, so both workers can read the
    same backing until the one join. Only the two successful worker results
    are exposed by the caller. -/
private def spans (s : Site) (root : String) (l r : Arm) (both unstarted trapped : String) : Emit Unit := do
  let left ← spanArm s l "left"
  let right ← spanArm s r "right"
  let dispatch ← helperName "dispatch"
  let outer ← helperName "loans"
  let words := (left.scalarFormals ++ right.scalarFormals).toList
  let formals := words.map (· ++ ":word")
  let x := left.normalized.outputs.toList
  let y := right.normalized.outputs.toList
  let outs := "status" :: x ++ y
  let labels := ["both","left_only","right_only","neither","unstarted"]
  let mut body := [parallel left.normalized right.normalized labels]
  for (label, code, missing) in [("both","0",[]),("left_only","1",y),
      ("right_only","2",x),("neither","3",x++y),("unstarted","4",x++y)] do
    body := body ++ [[label++":"]] ++ missing.map (fun dst => ["set",dst,"0"]) ++
      [["set","status",code],["return","ok"]]
  helper s dispatch (["left:span","right:span"] ++ formals) outs body
  helper s outer ("root:span" :: formals) outs
    [["locals","count?:word","left?:span","right?:span"],["span.len","count","root"],
     ["span.open","left","root","0","count","else","unopened"],
     ["span.open","right","root","0","count","else","only_left"],
     ["call",dispatch,"left","right"] ++ words ++ outs ++ ["->","selected","failed"],
     ["selected:"],["drop","right"],["drop","left"],["return","ok"],
     ["failed:"],["drop","right"],["only_left:"],["drop","left"],["unopened:"],["return","err"]]
  let status ← localSlot "?:word"
  let done_ ← fresh
  let other ← fresh
  emitInvocation s outer ([root] ++ (left.scalarActuals ++ right.scalarActuals).toList ++
    (status :: (l.outputs ++ r.outputs).toList)) (.branch done_ trapped)
  mark s done_
  emit s ["eq",status,"0","->",both,other]
  mark s other
  emit s ["eq",status,"4","->",unstarted,trapped]

private def mutableArm (site : Site) (a : Arm) (side : String) : Emit SpanArm := do
  let mut inputs := #[]
  let mut actuals := #[]
  let mut formals := #[]
  for cap in a.inputs do
    match cap with
    | .mutableBytes _ _ _ => inputs := inputs.push (.mutableBytes side "0" "0")
    | .word home =>
      let name := s!"{side}_in{actuals.size}"
      inputs := inputs.push (.word name)
      actuals := actuals.push home
      formals := formals.push name
    | _ => problem site "S_VIEW" "mutable tasks require one edit Bytes window and word captures per worker"
  return {normalized := {a with inputs,outputs := (Array.range a.outputs.size).map fun i => s!"{side}_out{i}"},
    scalarActuals := actuals, scalarFormals := formals}

/-- Keep one exact mutable root and its cut together until Core checks the
    call windows. The inner dispatch sees distinct incoming mutable roots.
    Core closes both argument windows on either ordinary helper exit. -/
private def partitions (s : Site) (root pivot : String) (l r : Arm)
    (both unstarted trapped : String) : Emit Unit := do
  let left <- mutableArm s l "left"
  let right <- mutableArm s r "right"
  let dispatch <- helperName "dispatch"
  let outer <- helperName "partition"
  let words := (left.scalarFormals ++ right.scalarFormals).toList
  let formals := words.map (· ++ ":word")
  let x := left.normalized.outputs.toList
  let y := right.normalized.outputs.toList
  let outs := "status" :: x ++ y
  let labels := ["both","left_only","right_only","neither","unstarted"]
  let mut body := [parallel left.normalized right.normalized labels]
  for (label, code, missing) in [("both","0",[]),("left_only","1",y),
      ("right_only","2",x),("neither","3",x++y),("unstarted","4",x++y)] do
    body := body ++ [[label++":"]] ++ missing.map (fun dst => ["set",dst,"0"]) ++
      [["set","status",code],["return","ok"]]
  helper s dispatch (["left:mutbytes","right:mutbytes"] ++ formals) outs body
  helper s outer (["root:mutbytes","pivot:word"] ++ formals) outs
    [["locals","count:word","tail:word"],["bytes.len","count","root"],
     ["le","pivot","count","else","unopened"],["sub","tail","count","pivot"],
     ["call",dispatch,"root[0,pivot]","root[pivot,tail]"] ++ words ++ outs ++ ["->","selected","unopened"],
     ["selected:"],["return","ok"],["unopened:"],["return","err"]]
  let status <- localSlot "?:word"
  let done_ <- fresh
  let other <- fresh
  emitInvocation s outer ([root,pivot] ++ (left.scalarActuals ++ right.scalarActuals).toList ++
    (status :: (l.outputs ++ r.outputs).toList)) (.branch done_ trapped)
  mark s done_
  emit s ["eq",status,"0","->",both,other]
  mark s other
  emit s ["eq",status,"4","->",unstarted,trapped]

def concurrencyStatement
    (eval : Expr → Emit Value) (bindResult : Token → Value → Emit Unit)
    (statements : Array Stmt → Emit Bool) (returnValues : Site → Value → Emit Unit)
    (worker : Token → Emit String) (group : Token) (body : Array Stmt) : Emit Bool := do
  let c ← read
  let parsed ← liftM <| scope c.path group body
  let s := group.toSite
  let child ← arm parsed.child eval worker
  let foreground ← arm parsed.foreground eval worker
  let rightWorker ← taskWorker parsed.child child
  let leftWorker ← if foreground.worker == child.worker then pure rightWorker else taskWorker parsed.foreground foreground
  let child := {child with worker := rightWorker}
  let foreground := {foreground with worker := leftWorker}
  let spanRoot := fun (a : Arm) => a.inputs.filterMap fun cap => match cap with
    | .words home => some home | _ => none
  let left := spanRoot foreground
  let right := spanRoot child
  let both ← fresh
  let unstarted ← fresh
  let trapped ← refusal
  if (partition? parsed).isSome then
    let roots := fun (a : Arm) => a.inputs.filterMap fun cap => match cap with
      | .mutableBytes root lo _ => some (root,lo) | _ => none
    let #[l] := roots foreground | problem s "S_VIEW" "missing foreground mutable partition"
    let #[r] := roots child | problem s "S_VIEW" "missing child mutable partition"
    unless l.1 == r.1 do problem s "S_VIEW" "mutable task windows must share one exact root"
    partitions s l.1 r.2 foreground child both unstarted trapped
  else if left.isEmpty && right.isEmpty then
    emit s (parallel foreground child [both,trapped,trapped,trapped,unstarted])
  else
    unless left.size == 1 && left == right do
      problem s "S_UNSUPPORTED" "both task arms must borrow the same incoming Words root"
    spans s left[0]! foreground child both unstarted trapped
  mark s unstarted
  returnValues s (Value.ofOperands #["1","0"])
  mark s both
  withScope do
    for (name, workerCall, fields) in [(parsed.foregroundName,parsed.foreground,foreground.outputs),
                                       (parsed.childName,parsed.child,child.outputs)] do
      let some ty ← typeOf? workerCall | problem s "S_TYPE" "missing worker binding type"
      bindResult name <| Value.ofOperands fields (kindOf c.types ty)
    statements parsed.tail

end Vive.Surface.Concurrency
