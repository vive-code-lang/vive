import Vive.Core.FieldProjection
import Vive.Source.Call

namespace Vive.Core.Syntax

/-- Name a permit's roots against the source inputs of the call. -/
def callLimit (p : Proc) (op : String) (args : List String) : Result (List Effects.Permit) := do
  let before := args.takeWhile fun w => !["->", "else", "?"].contains w
  let call ← Vive.Source.Call.parseInputs before
  Effects.parseLimit op (call.operands.getD (p.args.map (·.name)))

def resultWord (callee : String) (pc : Nat) (src dst : String) :=
  s!"result of call {callee} {src} => {dst} (instruction {pc})"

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
    return { proc with body := proc.body.push { line with content := "call" :: callee :: (actuals.toList ++ edge) } }
  let (suffix, success) := match edge with
    | ["->", yes, no] => (["else", no], some yes)
    | _ => (edge, none)
  let mut body := proc.body.push { line with content := "call" :: callee :: (actuals.toList ++ suffix) }
  for (dst, word) in results do body := body.push (plain ["set", dst, word])
  if let some label := success then body := body.push (plain ["jump", label])
  return { proc with body }

end Vive.Core.Syntax
