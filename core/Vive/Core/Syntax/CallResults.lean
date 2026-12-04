import Vive.Core.FieldProjection
import Vive.Source.Call

namespace Vive.Core.Syntax

/-- Name a permit's roots against the source inputs of the call. -/
def limitFor (p : Proc) (op : String) (args : List String) : Result (List Effects.Permit) := do
  let call ← Vive.Source.Call.parseInputs args
  Effects.parseLimit op (call.operands.getD (p.args.map (·.name)))

def callLimit (p : Proc) (op : String) (args : List String) :=
  limitFor p op (args.takeWhile fun w => !["->","else","?"].contains w)

def resultWord (callee : String) (pc : Nat) (src dst : String) :=
  s!"result of call {callee} {src} => {dst} (instruction {pc})"

def stageResults (p : Proc) (line : Line) (callee : String) (args edge : List String)
    (emit : List String → List String → Result Line) : Result Proc := do
  let plain := fun words => ({ location := line.location, content := .text words } : Line)
  let mut proc := p
  let mut actuals := #[]
  let mut results : Array (String × String) := #[]
  for (src, dst?) in ← Vive.Source.Call.resultArguments args do
    if let some dst := dst? then
      if results.any (fun result => result.1 == dst) then throw s!"duplicate scalar call result '{dst}'"
      let word := resultWord callee p.body.size src dst
      proc := { proc with locals := proc.locals ++ [{ name := word, ty := .word, location := some line.location }] }
      proc := {proc with body := proc.body.push (plain ["set",word,src])}
      actuals := actuals.push word
      results := results.push (dst, word)

    else actuals := actuals.push src
  if results.isEmpty then
    return { proc with body := proc.body.push (← emit actuals.toList edge) }
  let (suffix, success) := match edge with
    | ["->", yes, no] => (["else", no], some yes)
    | _ => (edge, none)
  let mut body := proc.body.push (← emit actuals.toList suffix)
  for (dst, word) in results do body := body.push (plain ["set", dst, word])
  if let some label := success then body := body.push (plain ["jump", label])
  return { proc with body }

/-- Pass an input through a private word, then publish the result on success.
    Source labels are bound before the copies and after all writebacks. -/
def appendCall (p : Proc) (line : Line) (callee : String) (rest : List String) : Result Proc := do
  let (line, rest) := match rest.dropWhile (· != "->") with
    | ["->", target] =>
      let args := rest ++ [target]
      ({ line with content := "call" :: callee :: args }, args)
    | _ => (line, rest)
  unless rest.contains "=>" do return {p with body := p.body.push line}
  let (args, edge) := rest.span fun arg => arg != "?" && arg != "else" && arg != "->"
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
