-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lowering.Calls

namespace Vive.Surface.Export.Span
open Lowering

/-- The adapter is shared by every call to the same physical callee. Its result
    words remain live on both exits; only a successful callee publishes new values.
    The caller commits these scratch results to its own destinations after success. -/
private def frame (site : Site) (callee : ProcedureLayout) (spanIndex : Nat) :
    Emit (String × Array String) := do
  let context ← read
  let base := "surface_span_frame_" ++ Identifier.component callee.name
  let mut name := base
  let mut attempt := 0
  -- Generated identifiers are valid Core spellings. Any authored function that owns
  -- such a spelling is indexed by that same name in the checked link environment.
  let occupied := fun (n : String) => context.links.contains n || context.providers.contains n
  while occupied name do
    attempt := attempt+1
    name := base ++ "_" ++ toString attempt
  let out := callee.outputs.mapIdx fun i _ => s!"r{i}"
  if (← get).helpers.any (fun d => d.procedure.any (·.name == name)) then return (name,out)
  let formals := callee.frame.formals.filter fun f => !callee.outputs.contains f.name
  let input := formals.toArray.mapIdx fun i _ => s!"p{i}"
  let root := input[spanIndex]!
  let geometry := #["start","count"]
  let ws := (input.zip formals.toArray).map fun (n,f) => n ++ ":" ++ f.type.get!
  let retained := (input ++ geometry ++ out).toList
  let signature := ["in"] ++ ws.toList ++ ((geometry ++ out).map (· ++ ":word")).toList ++
    ["ok"] ++ retained ++ ["err"] ++ retained
  let signature' ← liftM <| Source.Signature.parse signature
  let siteLine := fun words => ({number := site.line,column := site.column,file := some context.path,words} : Source.Line)
  let destinations := out.mapIdx fun i _ => s!"next{i}"
  -- The callee writes its outputs into vacant places. Its successful edge transfers
  -- those words to live result carriers; refusal leaves the carriers untouched.
  let mut body := #[siteLine ("locals" :: "child?:span" :: (destinations.map (· ++ "?:word")).toList),
    siteLine ["span.open","child",root,"start","count","else","unopened"],
    siteLine (["call",callee.name] ++ ((input.set! spanIndex "child") ++ destinations).toList ++ ["->","selected","trapped"]),
    siteLine ["selected:"]]
  for (r,temporary) in out.zip destinations do
    body := (body.push (siteLine ["clear",r])).push (siteLine ["move",temporary,r])
  body := body ++ #[siteLine ["drop","child"],siteLine ["return","ok"],siteLine ["trapped:"],
    siteLine ["drop","child"],siteLine ["return","err"],siteLine ["unopened:"],siteLine ["return","err"]]
  addHelper {
    header := siteLine (["private","proc",name] ++ signature)
    body, procedure := some ⟨name,signature',false⟩
  }
  return (name,out)

/-- Geometry was checked at its original evaluation site, before any subsequent
    argument can fail. Only the adapter creates and ends the child borrow. -/
def invoke (site : Site) (layout : ProcedureLayout) (actuals : Array String) (spanIndex : Nat)
    (first count : String) (ty : Ty) (dest : Option (Array String) := none) : Emit Value := do
  let (name,resultNames) ← frame site layout spanIndex
  let start ← slot; emit site ["set",start,first]
  let length ← slot; emit site ["set",length,count]
  let results ← resultNames.mapM fun _ => do
    let n ← slot; emit site ["set",n,"0"]; return n
  emit site (["call",name] ++ (actuals ++ #[start,length] ++ results).toList ++ ["else",← refusal])
  let outputs := dest.getD results
  if dest.isSome then
    for (target,result) in outputs.zip results do emit site ["set",target,result]
  return Value.ofOperands outputs (kindOf (← read).types ty)

end Vive.Surface.Export.Span
