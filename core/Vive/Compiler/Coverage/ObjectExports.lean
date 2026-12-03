-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.ObjectExports
import Vive.Compiler.ProofReport

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

/-- The public pointer-and-count ABI for a graph using object views. -/
def objectExport? (g : Checked) (q : CheckedProc) (product : Thunk (Result C.Export)) : Option Value := do
  guard (Native.ObjectC.applicable g && q.decl.args.any (fun i => i.ty.isByteView || (i.ty matches .view ..)))
  let name := q.decl.name
  let req : Rendered.Request := {symbol := "vive_entry"}
  let .ok callable := req.prepare g name | return unsupported g name none "missing public lowering"
  match Rendered.ObjectExports.readArtifact g callable.lowering name "vive_entry" product.get with
  | .error why => return unsupported g name none why
  | .ok e =>
    let names := ["definition","preflight_iff","runtime","declined","entered","execution","defined","produces","returns",
      "resultBytes","inputBytes","frame"]
    let body := proved ("Vive.Compiler.Rendered.ObjectExports.readArtifact" ::
        names.map ("ViveProofs.Renderer.Objects.Public." ++ ·))
      ["The public C definition, pointer element types, nested worker declarations and labeled bodies are parsed from the complete export",
       "Preflight accepts exactly representable counts and addresses, alignment for nonempty typed inputs and disjoint ranges involving a writer. Rejection returns false before the worker with the original bytes",
       "An admitted public call has precisely the original selected source's terminating statuses and byte effects. If the worker refuses, its earlier view edits remain visible",
       "Success publishes each live scalar result to its own pointer in little-endian order. Publication preserves the source's final input bytes, including other spans of the same allocation",
       "Every finite invocation in the model has defined behavior"]
      ["For an admitted call the initial slots have the declared types, occupancy and scalar representations. Each supplied view has its complete extent in a live backing allocation, and each result pointer denotes aligned writable storage",
       "Region sizes fit size_t, addresses do not wrap, and allocation bases support the alignments of typed window openings inside the worker",
       "The range helpers implement the specified policy, as proved for a checked active runtime header",
       "LP64 little-endian C ABI, valid restrict and typed pointers, integer macros, arithmetic signed right shift, GCC/Clang overflow builtins and active C layout assertions. The C frontend, compilation and machine execution are trusted"]
    let w := e.wrapper.header
    let members := e.worker.link.image.all
    return counted body [("workers",encode members.length),("blocks",encode ((members.map (fun f => (Native.ObjectC.Group.positions f.proc).length)).sum)),("optimized",encode true),
      ("parameters",encode w.parameters.length),("results",encode (C.Objects.Public.destinations w.parameters).length),
      ("geometry",encode w.geometry.length),("ranges",encode w.tests.length)]

end Vive.Compiler.Coverage
