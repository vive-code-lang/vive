-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.ObjectWorkers
import Vive.Compiler.ProofReport

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

def renderedObjectWorker? (g : Checked) (l : Native.Lowering) (root : String) : Option Value := do
  guard (Native.ObjectC.applicable g)
  let .ok worker := Rendered.ObjectWorkers.verify g l root | none
  let names := ["definition","activations","referent","execution","location","defined","source_to_c","c_to_source","returns"]
  let body := proved ("Vive.Compiler.Rendered.ObjectWorkers.verify" :: names.map ("ViveProofs.Renderer.Objects." ++ ·))
    ["Each reached C worker parses from its named definition in the emitted translation unit. The declaration table determines the object layouts",
     "Every finite prefix has defined operations in the model. At its fuel limit the location, stack, live values and entire allocation table agree with the optimized reference continuation",
     "At every block the object pointers in the active function resolve to the captured bytes in their own or a suspended activation. Selecting a field yields its declared value",
     "The original selected source and the emitted worker have identical return statuses, public tuples and final allocation contents in both directions, including earlier writes on a path that refuses"]
    ["Initially present values have the declared types, occupancy and physical representations. Each descriptor refers to its full element extent in a live allocation",
     "Region lengths fit size_t, addresses do not wrap, and region bases support the alignments of typed window openings in the worker",
     "LP64 little-endian C ABI, valid distinct argument slots and restrict pointers, active C layout assertions, integer macros, arithmetic signed right shift, GCC/Clang overflow builtins and headers",
     "The native C frontend, compilation, ABI realization and machine execution are trusted"]
  let members := worker.certificate.link.image.all
  return counted body [("workers",encode members.length),("blocks",encode ((members.map (fun f => (Native.ObjectC.Group.positions f.proc).length)).sum)),("optimized",encode true)]

end Vive.Compiler.Coverage
