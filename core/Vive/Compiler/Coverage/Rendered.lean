-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Core.Native.ScalarC

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

/-- Compare the prepared source graph (before optimization) with the
    complete text of its selected worker from the native renderer. -/
def renderedWorker (graph : Checked) (l : Native.Lowering) (root : String) : Value := Id.run do
  if let some (pc,why) := (graph.findProc? root).bind Native.ScalarC.Workers.outside? then
    return unsupported graph root pc why
  match Native.ScalarC.verify graph l root with
  | .error why => return unsupported graph root none why
  | .ok checked =>
    let body := proved
      ["ViveProofs.Renderer.Workers.issued_agreement","ViveProofs.Renderer.Workers.validated_prefix"]
      ["The entire emitted C worker definition parses and executes in the scalar C model",
       "Each finite run agrees with Reference on control, status and all live scalar values",
       "For every instruction fuel the worker either returns or can continue. No modeled undefined C operation occurs"]
      ["Initially present declared inputs. Distinct writable integer objects whose initialized values match live Core slots",
       "32-bit C int, exact-width two's-complement types, signed __int128, arithmetic signed right shift and GCC/Clang overflow builtins",
       "Standard headers and macros, valid pointer parameters and their restrict contracts",
       "The C frontend's interpretation of this fragment, caller ABI, C compilation and machine execution remain trusted"]
    return counted body [("blocks",encode checked.image.certificate.pcs.length)]

end Vive.Compiler.Coverage
