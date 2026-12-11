-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport.Claims
import Vive.Compiler.ValueABI.Rendered.Services

/-! Read a public word call through the physical, stateful worker
    semantics. A closed graph reduces to its ordinary execution. -/
namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)
open ValueABI.Rendered.Services (Call)

private def service (c : Call src tgt root n k false action) (profiled : Bool) :=
  let local_ := Optimization.providerFree src
  let names := if profiled then ["profiled","profile_defined","invalid_profile"] else ["correspondence","defined","invalid_destination"]
  let names := if k == 0 then names ++ [if profiled then "profile_status_iff" else "status_iff"] else names
  let names := if local_ then [if profiled then "local_profile" else "local_call","any_service"] ++ names else names
  let result := if k == 0 then
      "The public function returns the selected procedure's bool status and preserves the caller store on both outcomes"
    else "Success publishes every initialized result word in order. Refusal preserves the caller store"
  let execution := if local_ then ["The ordinary source execution and physical C call have the same terminating statuses and results. Every return preserves the host state"]
    else ["The selected Reference graph and physical C call agree in both directions on termination, status, results and final provider state",
          "Each provider resolves to a matching prototype and staged C adapter"]
  let claims := [result,"Every finite call budget avoids an undefined C operation"] ++ execution
  let claims := if profiled then claims ++ ["The same contract holds under either optimization profile"] else claims
  let assumptions := ["The C toolchain implements the modeled exact-width operations, runtime helpers and macro environment"]
  let assumptions := if local_ then assumptions else assumptions ++
    ["Synchronous host providers supply the promised word stages for each return status and do not escape borrowed pointers"]
  let assumptions := if k == 0 then assumptions else assumptions ++
    ["The caller supplies writable result cells. For multiple outputs the wrapper checks the ranges before invoking its worker"]
  counted ((if local_ then proved else conditional) (names.map ("ViveProofs.ABI.Tuple.Services." ++ ·)) claims assumptions)
    [("inputWords",encode n),("resultWords",encode k),("providers",encode c.product.providers.length),
     ("workers",encode c.certified.chain.image.members.length)]

def serviceReport (q : CheckedProc) (g : Checked) (lowering : Result Native.Lowering) (product : C.Export) : Result Value := do
  let l ← lowering
  let k := q.decl.args.countP (!·.live)
  let n := q.decl.args.length-k
  let choices := Optimization.choices l
  if C.Scalar.Preprocessor.sensitive product.unit then
    let p ← ValueABI.Rendered.Services.profiled g l.graph q.decl.name n k false (.ok product) choices
    return service p.cold true
  let p ← ValueABI.Rendered.Services.read g l.graph q.decl.name n k false (.ok product) choices
  return service p false

/-- A closed frame can keep initialized output slots on refusal,
    since the caller sees only the flag in that case. -/
def localReport (q : CheckedProc) (g : Checked) (lowering : Result Native.Lowering)
    (product : Thunk (Result C.Export)) (ordinary : Value) : Value := Id.run do
  let .object fields := ordinary | return ordinary
  let some (.string "unsupported") := fields.lookup "status" | return ordinary
  unless Optimization.providerFree g do return ordinary
  let .ok p := product.get | return ordinary
  let .ok report := serviceReport q g lowering p | return ordinary
  return report

end Vive.Compiler.Coverage
