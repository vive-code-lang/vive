-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lowering.Emit

namespace Vive.Surface.Lowering.Observe

/-- The left value has already been read. Keep its home valid across
    evaluation of the right operand, including nested calls and branches. -/
@[inline] def hold (left : Value) (right : Emit α) : Emit α := do
  if (← get).observed.isNone || left.operand.toNat?.isSome then return ← right
  let start := (← get).lines.size
  let result ← right
  modify fun st =>
    let stop := st.lines.size
    let read : Frame.ScalarRead := ⟨left.operand,left.operand,start,stop⟩
    if start == stop then st
    else {st with observed := st.observed.map fun o => {o with reads := o.reads.push read}}
  return result

@[inline] def predicate (op x y : String) (edge : Frame.Alternatives) : Emit Unit :=
  modify fun st => {st with observed := st.observed.map fun o =>
    {o with predicates := o.predicates.push ⟨op,false,x,y,st.lines.size,edge⟩}}

@[inline] def test (route : Option (Frame.BooleanContext String)) (op x y : String) : Emit Unit := do
  if let some dest := route then predicate op x y (.condition dest)

/-- Validate expanded unsigned operations with their complete overflow
    checks. A guard removed by interval analysis needs separate evidence. -/
@[inline] def operator (t : Token) (left right : Value) (perform : Emit Value) : Emit Value := do
  if (← get).observed.isNone then return ← perform
  let start := (← get).lines.size
  let result ← perform
  let stop := (← get).lines.size
  let op := t.text
  if (comparison? op).isSome then return result
  let full := match op with
    | "+" | "-" => 2
    | "*" => 3
    | "<<" | ">>" =>
      let guards := if right.operand.toNat?.any (· < 64) then 0 else 1
      1 + guards + (if op == "<<" then 2 else 0)
    | _ => 1
  if stop - start < full then return result
  let edge ← if full > 1 || op == "/" || op == "%" then some <$> refusal else pure none
  modify fun st =>
    let u : Frame.Calculation := ⟨op,false,left.operand,right.operand,result.operand,start,stop,edge,false⟩
    {st with observed := st.observed.map fun o => {o with calculations := o.calculations.push u}}
  return result

end Vive.Surface.Lowering.Observe
