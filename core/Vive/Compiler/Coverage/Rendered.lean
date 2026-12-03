-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Compiler.Rendered

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

private def target := [
  "Initially present declared inputs. Distinct writable integer objects whose initialized values match live Core slots",
  "32-bit C int, exact-width two's-complement types, signed __int128, arithmetic signed right shift and GCC/Clang overflow builtins",
  "Zero-count helpers count the leading or trailing empty positions, including all 64 for a zero word",
  "Active selection helpers, if used, implement their word contracts (Header.Selection.inspect checks the runtime bodies)",
  "Standard headers and macros, valid pointer parameters and their restrict contracts",
  "The C frontend's interpretation of this fragment, caller ABI, C compilation and machine execution remain trusted"]

private def execution := [
  "The entire emitted C worker definition parses and executes in the scalar C model",
  "For every instruction fuel its execution avoids modeled undefined operations"]

/-- Compare the original specialized source graph to the complete
    emitted worker, either directly or using an optimization certificate. -/
def renderedWorker (graph : Checked) (l : Native.Lowering) (root : String) : Value := Id.run do
  let outside := fun (g : Checked) => (g.findProc? root).bind Native.ScalarC.Workers.outside?
  if let some (pc,why) := outside graph then
    if (outside l.graph).isSome then return unsupported graph root pc why
  match Rendered.verify graph l root with
  | .error why => return unsupported graph root none why
  | .ok (.direct checked) =>
    let body := proved
      ["ViveProofs.Renderer.Workers.issued_agreement","ViveProofs.Renderer.Workers.validated_prefix"]
      (execution ++ ["Each finite run agrees with Reference on control, status and the live scalar values bound to C objects"])
      target
    return counted body [("blocks",encode checked.image.certificate.pcs.length),("optimized",encode false)]
  | .ok (.optimized checked) =>
    let body := proved
      ["ViveProofs.Renderer.Optimization.source_to_c","ViveProofs.Renderer.Optimization.c_to_source",
       "ViveProofs.Renderer.Optimization.defined"]
      (execution ++ ["Every completed original Reference run has a matching C return and conversely",
        "The status and public parameter values agree. Private locals and fuel may differ"])
      (["Ordinary Reference execution with typed arguments and the closed provider"] ++ target)
    return counted body [("blocks",encode checked.chain.image.certificate.pcs.length),("optimized",encode true)]

end Vive.Compiler.Coverage
