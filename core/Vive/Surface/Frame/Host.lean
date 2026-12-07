-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Parser
import Vive.Surface.Host.Path

namespace Vive.Surface.Frame

/-- Resolve the same nominal paths as the provider frontend using the frame
    declaration interface. Admission checks the concrete slots in Core. -/
private def RecordShapes.hostElement? (shapes : RecordShapes) (ty : String) : Option Ty :=
  if ty == "str" then some .text else Ty.host <$> shapes.hostName? ty

def RecordShapes.hostType? (shapes : RecordShapes) (ty : String) : Option Ty := do
  if ty == "word" then return .rawWord
  if ty == "bool" then return .named "Bool"
  if ty.startsWith "slice" then
    if let .ok ("slice",[elem]) := Core.typeApplication ty then
      return .hostSlice (← shapes.hostElement? elem)
  shapes.hostElement? ty

def hostPath? (e : Expr) : Compile (Option Host.Path) := do
  let st ← get
  let lookup := fun n => st.types[(st.binding? n).getD n]?.bind st.shapes.hostType?
  let field := fun recName member => do
    let some ty := st.shapes.hostField? recName member | throw s!"unknown host field {recName}.{member}"
    let some resolved := st.shapes.hostType? ty | throw s!"unsupported host field '{ty}'"
    pure resolved
  match Host.resolveWith field lookup e with
  | .ok path => pure path
  | .error reason => problem (e.site.token "") reason

partial def hostType? (e : Expr) : Compile (Option String) := do
  match e with
  | .propagate _ arg => hostType? arg
  | .name t => do
    let ty ← nameType t.text
    let shapes := (← get).shapes
    return ty.filter fun n => (shapes.hostType? n).isSome
  | .field .. | .index .. =>
    return (← hostPath? e).bind (Host.storage ·.type)
  | _ => return none

def readHost (index : Expr → Compile String) (path : Host.Path) (dest : Option String) : Compile String := do
  let mut source ← resolve path.root.text
  for (step,i) in path.steps.toList.zipIdx do
    let ty := match step with
      | .field _ _ _ ty | .index _ _ ty => ty
      | .length _ => Ty.rawWord
    let storage := (Host.storage ty).get!
    let out ← if i+1 == path.steps.size && (← dest.mapM placeType).join == some storage then pure dest.get!
      else freshSlot storage
    match step with
    | .field site record member _ => emit site ["field",out,source,record ++ "." ++ member]
    | .index site pos _ => emit site ["get",out,source,← index pos,"?"]
    | .length site => emit site ["len",out,source]
    source := out
  return source

end Vive.Surface.Frame
