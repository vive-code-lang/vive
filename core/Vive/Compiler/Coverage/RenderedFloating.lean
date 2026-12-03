-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC
import Vive.Compiler.ProofReport

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

/-- Inspect floating workers using the original selected graph, even
    when the prepared lowering contains optimized procedures. -/
def renderedFloating? (graph : Checked) (l : Native.Lowering) (root : String) : Option Value := do
  let q ← graph.findProc? root
  guard (q.decl.slots.any (fun s => s.ty matches .fp _))
  if (Reference.FloatingSequence.certify graph.records q).isNone then
    let pc := q.code.findIdx? fun
      | .step (.scalar _ op) .. => !op.floating
      | .ret _ => false
      | _ => true
    return unsupported graph root pc "The floating C reader expects a sequence of IEEE instructions with return exits"
  match Native.FloatingC.inspect graph l root with
  | .error why => return unsupported graph root none why
  | .ok checked =>
    let body := proved
      ["ViveProofs.Renderer.Floating.issued_refinement", "ViveProofs.Renderer.Floating.issued_canonical",
       "ViveProofs.Renderer.Floating.issued_status"]
      ["The complete emitted C definition parses and terminates in the scalar C model",
       "Each finite prefix avoids undefined operations in the model",
       "Its status and every initialized numeric slot correspond to a permitted execution of the original selected Core worker",
       "With canonical arithmetic NaNs the same result matches the deterministic reference"]
      ["The supplied argument tuple has the declared types and occupancy",
       "The modeled call has distinct writable objects for the declared positions and valid restrict pointers",
       "The platform rounds each IEEE primitive at the indicated precision to nearest, ties to even, with gradual underflow and quiet arithmetic NaNs",
       "The C frontend, standard macros, runtime bitcast helpers, call ABI, C compilation and machine execution are trusted"]
    return counted body [("blocks", encode checked.image.definition.worker.blocks.length), ("optimized", encode false)]

end Vive.Compiler.Coverage
