import Vive.Core.FieldProjection
import Vive.Source.Call

namespace Vive.Core.Syntax

/-- Name a permit's roots against the source inputs of the call. -/
def limitFor (p : Proc) (op : String) (args : List String) : Result (List Effects.Permit) := do
  let call ← Vive.Source.Call.parseInputs args
  Effects.parseLimit op (call.operands.getD (p.args.map (·.name)))

def callLimit (p : Proc) (op : String) (args : List String) :=
  limitFor p op (args.takeWhile Vive.Source.Call.argument)

def resultWord (callee : String) (pc : Nat) (src dst : String) :=
  s!"result of call {callee} {src} => {dst} (instruction {pc})"

def stageResults (p : Proc) (line : Line) (callee : String) (args edge : List String)
    (emit : List String → List String → Result Line) : Result Proc := do
  let plain := fun words => ({ location := line.location, content := .text words } : Line)
  let inputs ← Vive.Source.Call.resultArguments args
  let mut seen : Std.HashSet String := {}
  for (_,dst?) in inputs do
    if let some dst := dst? then
      if seen.contains dst then throw s!"duplicate scalar call result '{dst}'"
      seen := seen.insert dst
  let plan := inputs.map fun arg => (arg.2.elim arg.1 (resultWord callee p.body.size arg.1), arg)
  let writes := plan.filterMap fun (word,src,dst?) => dst?.map (word,src,·)
  let mut body := p.body
  for (word,src,_) in writes do
    body := body.push (plain ["set",word,src])
  let (suffix, success) := match writes, edge with
    | _ :: _, ["->", yes, no] => (["else", no], some yes)
    | _, _ => (edge, none)
  body := body.push (← emit (plan.map Prod.fst) suffix)
  for (word,_,dst) in writes do body := body.push (plain ["set",dst,word])
  if let some label := success then body := body.push (plain ["jump",label])
  -- The private word stands for the written source, including its frame identity.
  let slots := writes.map fun (name,src,_) =>
    ({ name, ty := .word, brand := (FieldProjection.declaredSlot? p src).bind (·.brand),
       location := some line.location } : Slot)
  return { p with body, locals := p.locals ++ slots }

/-- Pass an input through a private word, then publish the result on success.
    Source labels are bound before the copies and after all writebacks. -/
def appendCall (p : Proc) (line : Line) (callee : String) (rest : List String) : Result Proc := do
  let (line, rest) := match rest.dropWhile (· != "->") with
    | ["->", target] =>
      let args := rest ++ [target]
      ({ line with content := "call" :: callee :: args }, args)
    | _ => (line, rest)
  unless rest.contains "=>" do return {p with body := p.body.push line}
  let (args, edge) := rest.span Vive.Source.Call.argument
  stageResults p line callee args edge fun xs suffix => pure {line with content := "call" :: callee :: (xs ++ suffix)}

def emitInvocation (line : Line) (name : String) (args suffix : List String) : Result Line := do
  let call := Vive.Source.Call.parse args
  return {line with content := .invoke ⟨name,call,← Check.Continuation.parse suffix⟩}

def appendSupplied (p : Proc) (line : Line) (c : Vive.Source.SuppliedCall) : Result Proc := do
  let edge := match c.suffix with
    | ["->",both] => ["->",both,both]
    | other => other
  let emit := emitInvocation line c.target
  if c.args.contains "=>" then stageResults p line c.target c.inputs edge emit
  else return {p with body := p.body.push (← emit c.inputs edge)}

end Vive.Core.Syntax
