import Vive.Values.IR

namespace Vive.Values.Syntax

private def resultArguments : List String → Result (List (String × Option String))
  | [] => return []
  | "=>" :: _ | [_, "=>"] => throw "expected a word on each side of '=>'"
  | src :: "=>" :: dst :: rest => do
    if dst == "=>" then throw "expected a result word after '=>'"
    return (src, some dst) :: (← resultArguments rest)
  | arg :: rest => return (arg, none) :: (← resultArguments rest)

/-- Pass an input through a private word, then publish the result on success.
    Source labels are bound before the copies and after all writebacks. -/
def appendCall (p : Proc) (line : Line) (callee : String) (rest : List String) : Result Proc := do
  unless rest.contains "=>" do return { p with body := p.body.push line }
  let (args, edge) := rest.span fun arg => arg != "?" && arg != "else" && arg != "->"
  let plain := fun words => ({ location := line.location, words } : Line)
  let mut body := p.body
  let mut locals := #[]
  let mut actuals := #[]
  let mut results : Array (String × String) := #[]
  for (src, dst?) in ← resultArguments args do
    if let some dst := dst? then
      if results.any (fun result => result.1 == dst) then throw s!"duplicate scalar call result '{dst}'"
      let word := s!"result of call {callee} {src} => {dst} (instruction {p.body.size})"
      locals := locals.push ({ name := word, ty := .word, location := some line.location } : Slot)
      body := body.push (plain ["set", word, src])
      actuals := actuals.push word
      results := results.push (dst, word)
    else actuals := actuals.push src
  let (suffix, success) := match edge with
    | ["->", yes, no] => (["else", no], some yes)
    | _ => (edge, none)
  body := body.push { line with words := "call" :: callee :: (actuals.toList ++ suffix) }
  for (dst, word) in results do body := body.push (plain ["set", dst, word])
  if let some label := success then body := body.push (plain ["jump", label])
  return { p with body, locals := p.locals ++ locals.toList }

end Vive.Values.Syntax
