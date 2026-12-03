-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Native
import Vive.Compiler.ProofReport
import Vive.Core.Native.ScalarC.Export

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

/-- Request the default external definition with one scalar output pointer. -/
def publicProduct (input : Checked) (root : String) : Result C.Export := do
  let emit ← exporter input ["vive_entry"] [] []
  emit root "vive_entry" .external

/-- Query concrete public definitions with integer parameters and one
    initially vacant parameter. The reader reports the first gap in
    the chosen worker or the actual exported definition. -/
def renderedExport (input graph : Checked) (q : CheckedProc) (types : TypeProof graph q.decl.name) : Option Value := do
  let d := q.decl
  guard (!d.isPrivate && !d.isMethod && d.params.isEmpty && d.nativeLeaf.isNone &&
    d.args.all (·.ty.intDomain?.isSome) && d.args.countP (!·.live) == 1)
  if let some (pc, why) := Native.ScalarC.Workers.outside? q then
    return unsupported graph d.name pc why
  match Native.ScalarC.inspectCall graph d.name (publicProduct input d.name) types with
  | .error why => return unsupported graph d.name none why
  | .ok checked =>
    let b := proved ["ViveProofs.Exports.preflight_correct", "ViveProofs.Exports.behavior"]
      ["The public function and its called worker parse from the same emitted C unit",
       "Input guards admit exactly the declared domains and refuse before invoking the worker",
       "On valid inputs the C function and the selected Reference graph agree at every worker block budget",
       "A successful call writes the result through the output pointer. Refusal preserves the caller store"]
      ["C integer parameters after conversion, and a valid writable pointer of the declared result type",
       "32-bit C int, exact-width two's-complement types, signed __int128, arithmetic signed right shift and GCC/Clang overflow builtins",
       "The C toolchain implements the modeled operations, headers, macros and function attributes"]
    return counted b [("blocks", encode checked.call.image.certificate.pcs.length),
      ("inputs", encode checked.call.inputs.length), ("guards", encode checked.call.adapter.checks.length)]

end Vive.Compiler.Coverage
