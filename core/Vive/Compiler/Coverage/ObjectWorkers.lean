-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.ObjectWorkers
import Vive.Compiler.ProofReport

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

def renderedObjectWorker? (g : Checked) (l : Native.Lowering) (root : String) : Option Value := do
  guard (Native.ObjectC.applicable g)
  let .ok worker := Rendered.ObjectWorkers.verify g l root | none
  let names := ["definition","execution","location","defined","source_to_c","c_to_source","returns"]
  let body := proved ("Vive.Compiler.Rendered.ObjectWorkers.verify" :: names.map ("ViveProofs.Renderer.Objects." ++ ·))
    ["The complete named C worker parses from its definition in the emitted translation unit. The declaration table determines the object layouts",
     "Every finite prefix has defined operations in the model. At its fuel limit the location, live values and entire allocation table agree with the optimized reference continuation",
     "The original selected source and the emitted worker have identical return statuses, public tuples and final allocation contents in both directions, including earlier writes on a path that refuses"]
    ["Initially present values have the declared types, occupancy and physical representations. Each descriptor refers to its full element extent in a live allocation",
     "Region lengths fit size_t, addresses do not wrap, and region bases support the alignments of typed window openings in the worker",
     "LP64 little-endian C ABI, valid distinct argument slots and restrict pointers, active C layout assertions, integer macros, arithmetic signed right shift, GCC/Clang overflow builtins and headers",
     "The native C frontend, compilation, ABI realization and machine execution are trusted"]
  return counted body [("blocks",encode worker.certificate.link.image.proc.code.size),("optimized",encode true)]

end Vive.Compiler.Coverage
