-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature
import Vive.Surface.Concurrency.Admission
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
  status : Option String := none
  deriving Inhabited

private def Arm.operands (a : Arm) : List String :=
  (a.inputs.map Capture.operand ++ a.status.toArray ++ a.outputs).toList

private def parallel (left right : Arm) (exits : List String) : List String :=
  ["parallel", left.worker] ++ left.operands ++
  ["|", right.worker] ++ right.operands ++ ["->"] ++ exits

private def arm (call : Expr) (eval : Expr → Emit Value) (worker : String) : Emit Arm := do
  let .call _ args := call | problem call.site "S_UNSUPPORTED" "task worker must be an ordinary call"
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
  return {worker,inputs,outputs}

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
  let signature := Source.Signature.words (inputs ++ outputs.map (· ++ "?:word")) ("=" :: outputs) ["="]
  let frame ← liftM <| Source.Signature.parse signature
  addHelper {header := line (["private","proc",name] ++ signature), procedure := some ⟨name,frame,false⟩,
             body := (instructions.map line).toArray}

/-- A parallel arm publishes a complete Source value on success. A package
    procedure can instead put two Source constructors on separate Core exits.
    Decode that boundary with the same call lowering used in a normal body. -/
private def taskWorker (call : Expr) (a : Arm) (name : String) (layout : ProcedureLayout) : Emit String := do
  let c ← read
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
    let signature := c.types.signatures[name]!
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

private structure FrameArm where
  normalized : Arm
  actuals : Array Capture
  formals : Array String

/-- Worker snapshots become distinct words. Readonly Bytes share one incoming
    descriptor. Span and edit workers receive two independently admitted loans. -/
private def frameArm (a : Arm) (side : String) : FrameArm := Id.run do
  let mut inputs := #[]
  let mut actuals := #[]
  let mut formals := #[]
  for cap in a.inputs do
    match cap with
    | .bytes _ => inputs := inputs.push (.bytes "root")
    | .words _ => inputs := inputs.push (.words side)
    | .mutableBytes .. => inputs := inputs.push (.mutableBytes side "0" "0")
    | .word _ =>
      let name := s!"{side}_in{actuals.size}"
      inputs := inputs.push (.word name)
      actuals := actuals.push cap
      formals := formals.push name
  let outputs := a.outputs.mapIdx fun i _ => s!"{side}_out{i}"
  return ⟨{a with inputs, outputs, status := a.status.map fun _ => "status"},actuals,formals⟩

private def view? (l r : Arm) : Option Capture :=
  (r.inputs ++ l.inputs).find? fun c => !(c matches .word ..)

/-- The right arm runs this child. The left runs all subsequent launches
    and finally the foreground. A joined refusal takes precedence over any
    later failure to launch. Only status zero exposes the collected values. -/
private def joinFrame (s : Site) (l r : Arm) (forward : Bool) : Emit Arm := do
  let left := frameArm l "left"
  let right := frameArm r "right"
  let words := (left.formals ++ right.formals).toList
  let formals := words.map (· ++ ":word")
  let x := left.normalized.outputs.toList
  let y := right.normalized.outputs.toList
  let outs := "status" :: x ++ y
  let labels := ["both","left_only","right_only","neither","unstarted"]
  let mut body := [parallel left.normalized right.normalized labels, ["both:"]]
  if l.status.isNone then body := body ++ [["set","status","0"]]
  body := body ++ [["return","ok"]]
  for (label, code, missing) in [("left_only","1",y),("right_only","2",x),
      ("neither","3",x++y),("unstarted","4",x++y)] do
    body := body ++ [[label++":"]] ++ missing.map (fun dst => ["set",dst,"0"]) ++
      [["set","status",code],["return","ok"]]
  let dispatch ← helperName "dispatch"
  let (target,extra) ← match view? l r with
    | some (.words root) => do
      helper s dispatch (["left:span","right:span"] ++ formals) outs body
      let outer ← helperName "loans"
      helper s outer ("root:span" :: formals) outs
        [["locals","count?:word","left?:span","right?:span"],["span.len","count","root"],
         ["span.open","left","root","0","count","else","unopened"],
         ["span.open","right","root","0","count","else","only_left"],
         ["call",dispatch,"left","right"] ++ words ++ outs ++ ["->","selected","failed"],
         ["selected:"],["drop","right"],["drop","left"],["return","ok"],
         ["failed:"],["drop","right"],["only_left:"],["drop","left"],["unopened:"],["return","err"]]
      pure (outer,#[Capture.words root])
    | some (.mutableBytes root lo hi) => do
      -- Prefix removal advances the borrowed base at each launch. Suffix
      -- removal keeps the original base, so its absolute low cut still fits.
      let pivot ← if forward then do
          let width ← slot
          emit s ["sub",width,hi,lo]
          pure width
        else pure lo
      let windows := ["root[0,pivot]","root[pivot,tail]"]
      helper s dispatch (["left:mutbytes","right:mutbytes"] ++ formals) outs body
      let outer ← helperName "partition"
      helper s outer (["root:mutbytes","pivot:word"] ++ formals) outs
        [["locals","count:word","tail:word"],["bytes.len","count","root"],
         ["le","pivot","count","else","unopened"],["sub","tail","count","pivot"],
         ["call",dispatch] ++ (if forward then windows.reverse else windows) ++ words ++ outs ++ ["->","selected","unopened"],
         ["selected:"],["return","ok"],["unopened:"],["return","err"]]
      pure (outer,#[Capture.mutableBytes root "0" "0",.word pivot])
    | other => do
      helper s dispatch ((if other.isSome then ["root:bytes"] else []) ++ formals) outs body
      pure (dispatch,other.toArray)
  let status ← match l.status with | some t => pure t | none => localSlot "?:word"
  return ⟨target,extra ++ left.actuals ++ right.actuals,l.outputs ++ r.outputs,some status⟩

def concurrencyStatement (eval : Expr → Emit Value) (statements : Array Stmt → Emit Bool)
    (group : Token) (body : Array Stmt) : Emit Bool := do
  let c ← read
  let parsed ← liftM <| scope c.path group body
  let s := group.toSite
  let mut workers : Std.HashMap String String := {}
  let mut arms := #[]
  for w in parsed.workers do
    let callee ← liftM <| sourceTarget c.fn.get! w.call
    let some layout := c.links[callee]? | problem w.call.site "S_CALL" s!"unknown worker {callee}"
    let a ← arm w.call eval layout.name
    let target ← match workers[a.worker]? with
      | some t => pure t
      | none => taskWorker w.call a callee layout
    workers := workers.insert a.worker target
    arms := arms.push {a with worker := target}
  let start : Arm ← if let some front := arms[parsed.children.size]? then pure front else do
    let idle ← helperName "idle"
    helper s idle ["-"] [] [["return","ok"]]
    pure {worker := idle, inputs := #[], outputs := #[]}
  let forward := (partition? parsed).any (·.forward)
  let mut left := start
  for i in (Array.range parsed.children.size).reverse do
    if i == 0 then break
    left ← joinFrame parsed.children[i]!.name.toSite left arms[i]! forward
  let right := arms[0]!
  let both ← fresh
  let unstarted ← fresh
  let trapped ← refusal
  let wrapped := (view? left right) matches some (.words ..) | some (.mutableBytes ..)
  if wrapped then left ← joinFrame s left right forward
  if c.loops.isSome then
    -- A back edge can leave the previous iteration's joined word cells live.
    for a in arms do
      for output in a.outputs do emit s ["clear",output]
    for status in left.status do emit s ["clear",status]
  let done_ ← if left.status.isSome then fresh else pure both
  if wrapped then
    emitInvocation s left.worker left.operands (.branch done_ trapped)
  else
    emit s (parallel left right [done_,trapped,trapped,trapped,unstarted])
  if let some status := left.status then
    let other ← fresh
    mark s done_
    emit s ["eq",status,"0","->",both,other]
    mark s other
    emit s ["eq",status,"4","->",unstarted,trapped]
  mark s unstarted
  publish s (← Aggregate.alternativeValue eval c.fn.get!.result 1 #[.literalAt s 0])
  mark s both
  withScope do
    for (w,a) in parsed.workers.zip arms do
      let some ty ← typeOf? w.call | problem s "S_TYPE" "missing worker binding type"
      bindResult w.name <| Value.ofOperands a.outputs (kindOf c.types ty)
    statements parsed.tail

end Vive.Surface.Concurrency
