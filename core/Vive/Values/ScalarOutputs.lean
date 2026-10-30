import Vive.Values.Check.Arguments
import Vive.Values.ValueInputs

namespace Vive.Values.ScalarOutputs

private def slotPrefix := "unused result "

private def bind (scope : ProcedureScope) (d : Proc) (line : Line) (spec : String)
    (args : List String) (pc : Nat) : Result (List String × List Slot) := do
  let (name, spellings) ← nameArg spec
  let callee ← scope.resolve d.origin name
  unless args.length == callee.args.length do throw s!"'{name}' expects {callee.args.length} arguments"
  let types ← match line.resolvedCall with
    | some ts => pure ts
    | none => spellings.mapM (parseTy d.params)
  let types ← if !callee.params.isEmpty && types.isEmpty && spellings.isEmpty then do
    let visible := ValueInputs.bodyScope d
    let mut bindings := []
    for ((arg, formal), pos) in (args.zip callee.args).zipIdx do
      unless arg == "_" do
        let (i, _) ← Check.callActual visible arg pos
        bindings ← Check.inferCallBinding name bindings formal.ty (Check.slotAt visible i).ty
    Check.inferredCallTypes name callee.params bindings
  else pure types
  let mut actuals := #[]
  let mut slots := #[]
  for ((arg, formal), pos) in (args.zip callee.args).zipIdx do
    if arg == "_" then
      let ty := formal.ty.subst (callee.params.zip types)
      unless ty.isScalar && !formal.live && callee.liveOnExit true formal && !callee.liveOnExit false formal do
        throw s!"cannot discard '{name}.{formal.name}': expected a vacant scalar returned only on success"
      let slot := s!"{slotPrefix}{pc}.{pos}"
      actuals := actuals.push slot
      slots := slots.push { name := slot, ty, location := some line.location }
    else
      actuals := actuals.push arg
  return (actuals.toList, slots.toList)

/-- Bind each unclaimed scalar result to a fresh local and drop it on the
    success edge. Both a callee refusal and a failed window preflight leave
    that local vacant. A declared slot named `_` keeps its ordinary meaning. -/
def expand (scope : ProcedureScope) (d : Proc) : Result Proc := do
  unless d.body.any (fun line => match line.words with
    | "call" :: _ :: rest => rest.contains "_"
    | _ => false) do return d
  if d.slots.any (·.name == "_") then return d
  if d.slots.any (·.name.startsWith slotPrefix) || d.body.any (fun line => line.words.any (·.startsWith slotPrefix)) then
    throw "reserved discarded result name in procedure"
  let mut body := #[]
  let mut locals := d.locals.toArray
  let mut starts := #[]
  for h : pc in [:d.body.size] do
    let line := d.body[pc]
    starts := starts.push body.size
    let "call" :: spec :: rest := line.words | body := body.push line; continue
    let (args, edge) := rest.span (fun s => s != "?" && s != "else" && s != "->")
    unless args.contains "_" do body := body.push line; continue
    let (actuals, slots) ← problemAt line.location (bind scope d line spec args pc)
    locals := locals ++ slots.toArray
    let toCall := fun edge => { line with words := "call" :: spec :: (actuals ++ edge) }
    let next := match edge with
      | ["->", yes, _] => d.labels.lookup yes
      | _ => some (pc + 1)
    -- A returning frame already forgets its scalar locals.
    if (next.bind (d.body[·]?)).any (fun l => l.words == ["return", "ok"] || l.words == ["return", "err"]) then
      body := body.push (toCall edge)
      continue
    match edge with
    | ["->", _, no] => body := body.push (toCall ["else", no])
    | _ => body := body.push (toCall edge)
    for slot in slots do
      body := body.push { location := line.location, words := ["drop", slot.name] }
    if let ["->", yes, _] := edge then
      unless next == some (pc + 1) do
        body := body.push { location := line.location, words := ["jump", yes] }
  let labels := d.labels.map fun (name, pc) =>
    (name, starts[pc]?.getD (body.size + (pc - d.body.size)))
  return { d with body, locals := locals.toList, labels }

end Vive.Values.ScalarOutputs
