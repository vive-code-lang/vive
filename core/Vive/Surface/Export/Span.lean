-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature
import Vive.Surface.Lowering.Calls

namespace Vive.Surface.Export.Span
open Lowering

/-- The adapter is shared by every call to the same physical callee and set of windowed formals. Its result
    words remain live on both exits; only a successful callee publishes new values.
    The caller commits these scratch results to its own destinations after success. -/
private def frame (site : Site) (callee : ProcedureLayout) (indices : Array Nat) :
    Emit (String × Array String) := do
  let context ← read
  let base := "surface_span_frame_" ++ Identifier.component callee.name ++ "_" ++ String.intercalate "_" (indices.toList.map toString)
  let mut name := base
  let mut attempt := 0
  let occupied := context.physicalNames
  -- A numeric suffix alone could name an additional window position.
  while occupied.contains name do
    attempt := attempt+1
    name := base ++ "_alt" ++ toString attempt
  let out := callee.outputs.mapIdx fun i _ => s!"r{i}"
  if (← get).helpers.any (fun d => d.procedure.any (·.name == name)) then return (name,out)
  let formals := callee.frame.formals.filter fun f => !callee.outputs.contains f.name
  let input := formals.toArray.mapIdx fun i _ => s!"p{i}"
  let geometry := indices.flatMap fun i => #[s!"start{i}",s!"count{i}"]
  let children := indices.map fun i => s!"child{i}"
  let ws := (input.zip formals.toArray).map fun (n,f) => n ++ ":" ++ f.type.get!
  let retained := (input ++ geometry ++ out).toList
  let entry := ws.toList ++ ((geometry ++ out).map (· ++ ":word")).toList
  let signature := Source.Signature.words entry retained retained
  let signature' ← liftM <| Source.Signature.parse signature
  let siteLine := fun words => ({number := site.line,column := site.column,file := some context.path,content := .text words} : Source.Line)
  let destinations := out.mapIdx fun i _ => s!"next{i}"
  -- The callee writes its outputs into vacant places. Its successful edge transfers
  -- those words to live result carriers; refusal leaves the carriers untouched.
  let mut body := #[siteLine ("locals" :: (children.map (· ++ "?:span") ++ destinations.map (· ++ "?:word")).toList)]
  let mut actuals := input
  for (i,child) in indices.zip children do
    body := body.push (siteLine ["span.open",child,input[i]!,s!"start{i}",s!"count{i}","else",s!"unopened{i}"])
    actuals := actuals.set! i child
  body := (body.push (siteLine (["call",callee.name] ++ (actuals ++ destinations).toList ++ ["->","selected","trapped"]))).push (siteLine ["selected:"])
  for (r,temporary) in out.zip destinations do
    body := (body.push (siteLine ["clear",r])).push (siteLine ["move",temporary,r])
  for child in children.reverse do body := body.push (siteLine ["drop",child])
  body := (body.push (siteLine ["return","ok"])).push (siteLine ["trapped:"])
  for (i,child) in (indices.zip children).reverse do
    body := body.push (siteLine ["drop",child])
    if i == indices[0]! then body := body.push (siteLine ["return","err"])
    body := body.push (siteLine [s!"unopened{i}:"])
  body := body.push (siteLine ["return","err"])
  addHelper {
    header := siteLine (["private","proc",name] ++ signature)
    body, procedure := some ⟨name,signature',false⟩
  }
  return (name,out)

/-- Geometry was checked at its original evaluation site, before any subsequent
    argument can fail. Only the adapter creates and ends the child borrow. -/
def invoke (site : Site) (layout : ProcedureLayout) (actuals : Array String)
    (windows : Array (Nat × String × String)) (ty : Ty) (dest : Option (Array String) := none) : Emit Value := do
  let (name,resultNames) ← frame site layout (windows.map (·.1))
  let mut geometry := #[]
  for (_,first,count) in windows do
    let start ← slot; emit site ["set",start,first]
    let length ← slot; emit site ["set",length,count]
    geometry := (geometry.push start).push length
  let results ← resultNames.mapM fun _ => do
    let n ← slot; emit site ["set",n,"0"]; return n
  emitInvocation site name (actuals ++ geometry ++ results).toList (.otherwise (← refusal))
  let outputs := dest.getD results
  if dest.isSome then
    for (target,result) in outputs.zip results do emit site ["set",target,result]
  return Value.ofOperands outputs (kindOf (← read).types ty)

end Vive.Surface.Export.Span
