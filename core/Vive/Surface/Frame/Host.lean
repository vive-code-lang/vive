-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Parser
import Vive.Surface.Host.Path

namespace Vive.Surface.Frame

def hostPath? (e : Expr) : Compile (Option Host.Path) := do
  let st ← get
  let lookup := fun n => st.types[(st.binding? n).getD n]?.bind st.calls.hostType?
  let field := fun recName member => do
    let some ty := st.shapes.hostField? recName member | throw s!"unknown host field {recName}.{member}"
    let some resolved := st.calls.hostType? ty | throw s!"unsupported host field '{ty}'"
    pure resolved
  match Host.resolveWith field lookup e with
  | .ok path => pure path
  | .error reason => problem (e.site.token "") reason

partial def hostType? (e : Expr) : Compile (Option String) := do
  match e with
  | .propagate _ arg => hostType? arg
  | .name t => do
    let ty ← operandType t
    let calls := (← get).calls
    return ty.filter fun n => (calls.hostType? n).isSome
  | .field .. | .index .. =>
    let calls := (← get).calls
    return (← hostPath? e).bind (calls.hostStorage? ·.type)
  | _ => return none

def readHost (index : Expr → Compile String) (path : Host.Path) (dest : Option String) : Compile String := do
  let mut source ← resolveOperand path.root
  let calls := (← get).calls
  let target := (← dest.mapM placeType).join.bind calls.hostType?
  for h : i in [:path.steps.size] do
    let step := path.steps[i]
    let ty := match step with
      | .field _ _ _ ty | .index _ _ ty => ty
      | .length _ => Ty.rawWord
    let storage := (calls.hostStorage? ty).get!
    let out ← if i+1 == path.steps.size && target == some ty then pure dest.get!
      else freshSlot storage
    match step with
    | .field site record member _ => emit site ["field",out,source,record ++ "." ++ member]
    | .index site pos _ => emit site ["get",out,source,← index pos,"?"]
    | .length site => emit site ["len",out,source]
    source := out
  return source

end Vive.Surface.Frame
