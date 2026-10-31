import Vive.Values.IR.Declarations

/-! A staged scalar result is private to the body until a successful return. -/
namespace Vive.Values.StagedResults

def destination (name : String) := s!"(result destination {name})"
def workingSlot (name : String) := s!"(result local {name})"

/-- Publish through ordinary checked moves. A jump to a successful return enters
    its first move. The refusal edges and all earlier effects keep their order. -/
def expand (d : Proc) : Result Proc := do
  let some directive := d.body[0]? | return d
  unless directive.words == ["stage", "results"] do return d
  if d.foreignSymbol.isSome || d.isMethod then throw "stage results requires a checked procedure body"
  let reserved := fun (s : String) => s.startsWith "(result destination " || s.startsWith "(result local "
  if d.slots.any (fun s => reserved s.name) || d.body.any (fun l => l.words.any reserved) then
    throw "reserved staged result name in procedure"
  unless d.body.size > 1 do throw s!"empty procedure '{d.name}' after 'stage results'"
  let results := d.args.filter fun s => s.ty.isScalar && d.isFreshSuccessResult s
  let mut starts := #[0]
  let mut body := #[]
  for h : i in [1:d.body.size] do
    let line := d.body[i]
    starts := starts.push body.size
    if line.words == ["return", "ok"] then
      for result in results do
        body := body.push { location := line.location, words := ["move", result.name, destination result.name] }
    body := body.push line
  let labels := d.labels.map fun (name, pc) =>
    (name, starts[pc]?.getD (body.size + (pc - d.body.size)))
  let copies := results.map fun s => { s with name := workingSlot s.name }
  return { d with body, labels, locals := d.locals ++ copies, stagedResults := results.map (·.name) }

end Vive.Values.StagedResults
