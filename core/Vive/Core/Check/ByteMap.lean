import Vive.Core.IR.Program

namespace Vive.Core

/-- Only the scalar's interface is constrained. A mapper can allocate, refuse,
    or fault under ordinary checked call semantics. -/
def MapSpec.checkMapper (spec : MapSpec) (p : Program) : Result Unit := do
  if spec.reverseInput && spec.inPlace then
    throw "reverse map requires a separate, disjoint destination"
  let some d := p.procs.find? (·.name == spec.mapper) | throw s!"unknown map procedure '{spec.mapper}'"
  let shape := match spec.capture with
    | none => "one in-place word"
    | some .word => "the element word and one captured word"
    | some .bytes => "the element word and one read-only byte view"
  let types := Ty.word :: spec.capture.toList.map MapCapture.ty
  unless d.args.length == types.length do
    throw s!"map procedure '{d.name}' must accept {shape}"
  unless d.params.isEmpty && d.args.map (·.ty) == types && d.args.all (fun x => x.live &&
      d.yes.contains x.name && d.no.contains x.name) do
    throw s!"map procedure '{d.name}' must retain {shape} on both exits"

end Vive.Core
