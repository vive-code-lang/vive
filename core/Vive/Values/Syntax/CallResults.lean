import Vive.Values.FieldProjection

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
def appendCall (records : List Record) (p : Proc) (line : Line) (callee : String) (rest : List String) : Result Proc := do
  let (line, rest) := match rest.dropWhile (· != "->") with
    | ["->", target] =>
      let args := rest ++ [target]
      ({ line with words := "call" :: callee :: args }, args)
    | _ => (line, rest)
  let elaborate := if records.isEmpty then rest.contains "=>"
    else rest.any (fun s => s == "=>" || FieldProjection.candidate s)
  unless elaborate do return { p with body := p.body.push line }
  let (args, edge) := rest.span fun arg => arg != "?" && arg != "else" && arg != "->"
  let plain := fun words => ({ location := line.location, words } : Line)
  let mut proc := p
  let mut actuals := #[]
  let mut results : Array (String × String) := #[]
  for (src, dst?) in ← resultArguments args do
    if let some dst := dst? then
      if results.any (fun result => result.1 == dst) then throw s!"duplicate scalar call result '{dst}'"
      let word := s!"result of call {callee} {src} => {dst} (instruction {p.body.size})"
      proc := { proc with locals := proc.locals ++ [{ name := word, ty := .word, location := some line.location }] }
      if let some (root, fields) := FieldProjection.path? src then
        proc ← FieldProjection.read records proc line root fields word
      else proc := { proc with body := proc.body.push (plain ["set", word, src]) }
      actuals := actuals.push word
      results := results.push (dst, word)
    else if let some (root, fields) := FieldProjection.path? src then
      let word := FieldProjection.actual src callee proc.body.size
      proc ← FieldProjection.read records proc line root fields word
      actuals := actuals.push word
    else actuals := actuals.push src
  if results.isEmpty then
    return { proc with body := proc.body.push { line with words := "call" :: callee :: (actuals.toList ++ edge) } }
  let (suffix, success) := match edge with
    | ["->", yes, no] => (["else", no], some yes)
    | _ => (edge, none)
  let mut body := proc.body.push { line with words := "call" :: callee :: (actuals.toList ++ suffix) }
  for (dst, word) in results do body := body.push (plain ["set", dst, word])
  if let some label := success then body := body.push (plain ["jump", label])
  return { proc with body }

end Vive.Values.Syntax
