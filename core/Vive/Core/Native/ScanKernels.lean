-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveScanSources
import Vive.Compiler.Check
import Vive.Core.Native.Prepare
import Vive.Core.Native.WorkerBody
import Vive.Core.Tabulate
import Vive.Source.Embedded

namespace Vive.Core.Native.Scan

private def compileKernel (k : Kernel) (graph : Checked) : Result String := do
  let root := k.root
  let some proc := graph.procs.find? (·.decl.name == root) | throw s!"missing scan kernel '{root}'"
  let inputs := proc.decl.args.zipIdx.filterMap fun (s,i) => if s.live then some i else none
  let l ← Lowering.prepare graph root "vv_scan_body_" false (separate := true) (inputs := some (({} : InputPlan).insert root inputs))
  let l : Lowering := {l with libraryScans := false}
  let defs ← WorkerBody.render (l.planWorkers (PreparedTables.empty.words l.graph) (fun _ => none)) none (fun _ => pure [])
  return String.intercalate "\n" (("#define vv_rt_scan_body_entry " ++ l.toModule.symbol root) :: defs)

/-- Related scans share a checked library. Delay both admission and
    specialization until an export needs the worker. -/
@[noinline] private def library (texts : Source.Texts) : Thunk (Result Checked) :=
  Thunk.mk fun _ => do Compiler.fromFiles (← Source.Files.embedded texts)

private def scans := library [("byte_scans.vive", Sources.byteScans)]
private def search := library [("byte_search.vive", Sources.byteSearch), ("word_byte_lanes.vive", Sources.wordByteLanes)]
private def floating := library [("ieee_bits.vive", Sources.ieeeBits), ("ieee_formats.vive", Sources.ieeeFormats)]

private def worker (input : Thunk (Result Checked)) (k : Kernel) : Thunk (Result String) :=
  input.map (·.bind (compileKernel k))

private def asciiKernel := worker scans .ascii
private def equalKernel := worker scans .equal
private def findKernel := worker search .find
private def rfindKernel := worker search .rfind
private def finiteKernel := worker floating .finite

private def kernel : Kernel → Thunk (Result String)
  | .ascii => asciiKernel
  | .equal => equalKernel
  | .find => findKernel
  | .rfind => rfindKernel
  | .finite => finiteKernel

def kernelDefinitions (m : Module) (used : List Kernel) : Result (List String) :=
  used.mapM fun k => do
    return (← (kernel k).get).replace "vv_rt_scan_body_" (k.stem m)

end Vive.Core.Native.Scan
