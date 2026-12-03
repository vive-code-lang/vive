-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Public
import Vive.Compiler.ValueABI.Rendered.Services
import Vive.Compiler.Rendered.Authority

/-!
# Conditional public exports

The regular report describes the default host request. Its companion
uses a preview with the precise declaration-origin list and checks
the public semantics of that product. The authority theorem governs
every choice of grants by the host, including the empty list.
-/
namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)
open ValueABI.Rendered.Services (Call)

private def service (c : Call src tgt root n k false action) (profiled : Bool) :=
  let names := if profiled then ["profiled","profile_defined","invalid_profile"] else ["correspondence","defined","invalid_destination"]
  let names := if k == 0 then names ++ [if profiled then "profile_status_iff" else "status_iff"] else names
  let result := if k == 0 then
      "The public function returns the selected procedure's bool status and preserves the caller store on both outcomes"
    else "Success publishes every initialized result word in order. Refusal preserves the caller store"
  let claims := [result,
    "The selected Reference graph and physical C call agree in both directions on termination, status, results and final provider state",
    "Each provider resolves to a matching prototype and staged C adapter. Every finite call budget avoids an undefined C operation"]
  let claims := if profiled then claims ++ ["The same contract holds under either optimization profile"] else claims
  let assumptions := ["Synchronous host providers supply the promised word stages for each return status and do not escape borrowed pointers",
    "The C toolchain implements the modeled exact-width operations, runtime helpers and macro environment"]
  let assumptions := if k == 0 then assumptions else assumptions ++
    ["The caller supplies writable result cells. For multiple outputs the wrapper checks the ranges before invoking its worker"]
  counted (conditional (names.map ("ViveProofs.ABI.Tuple.Services." ++ ·)) claims assumptions)
    [("inputWords",encode n),("resultWords",encode k),("providers",encode c.product.providers.length),
     ("workers",encode c.certified.chain.image.members.length)]

private def serviceReport (q : CheckedProc) (g : Checked) (u : Products) (product : C.Export) : Result Value := do
  let l ← u.lowering.get
  let k := q.decl.args.countP (!·.live)
  let n := q.decl.args.length-k
  let choices := Optimization.choices l
  if C.Scalar.Preprocessor.sensitive product.unit then
    let p ← ValueABI.Rendered.Services.profiled g l.graph q.decl.name n k false (.ok product) choices
    return service p.cold true
  let p ← ValueABI.Rendered.Services.read g l.graph q.decl.name n k false (.ok product) choices
  return service p false

private def payload (input g : Checked) (q : CheckedProc) (types : TypeProof g q.decl.name) (units : Products)
    (product : C.Export) : Value :=
  let fallback := fun () => renderedExport input g q types {units with external := Thunk.pure (.ok product)}
  if q.decl.args.all (·.ty == .word) then
    match serviceReport q g units product with
    | .ok claim => claim
    | .error why =>
      if let some (.object fields) := fallback () then
        match fields.lookup "status" with
        | some (.string "proved") | some (.string "conditional") => .object fields
        | _ => unsupported g q.decl.name none why
      else unsupported g q.decl.name none why
  else (fallback ()).getD (unsupported g q.decl.name none "unsupported public signature")

private def qualified (names : List String) : Value → Value
  | .object fields =>
    let fields := fields.map fun
      | ("status",.string "proved") => ("status",.string "conditional")
      | ("theorems",.array refs) => ("theorems",.array (.string "ViveProofs.Exports.Authority.issues_iff" :: refs))
      | ("claims",.array items) => ("claims",.array
          (.string "The host request emits this exact C product if and only if its grant list contains every required name" :: items))
      | ("assumptions",.array items) => ("assumptions",.array (.string "The host explicitly supplies the listed module grants" :: items))
      | pair => pair
    .object (("requiredGrants",encode names) :: fields)
  | report => report

def grantedExport (input graph : Checked) (q : CheckedProc) (types : TypeProof graph q.decl.name)
    (units : Products) : Option Value :=
  match required : Rendered.Authority.required graph with
  | .error _ | .ok [] => none
  | .ok names =>
    match Rendered.Authority.preview publicRequest input graph q.decl.name required with
    | .ok p => some (qualified names (payload input graph q types units p.product))
    | .error e => some (withField (unsupported graph q.decl.name none e) "requiredGrants" (encode names))

def publicReports (input graph : Checked) (q : CheckedProc) (types : TypeProof graph q.decl.name)
    (units : Products) : List (String × Value) :=
  match renderedExport input graph q types units with
  | none => []
  | some result => ("renderedExport",result) :: (grantedExport input graph q types units).toList.map ("grantedExport", ·)

end Vive.Compiler.Coverage
