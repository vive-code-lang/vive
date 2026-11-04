-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Native.Prepare
import Vive.Core.Native.WorkerBody
import Vive.Core.Tabulate

namespace Vive.Core.Native.Scan

private def compileKernel (k : Kernel) : Result String := do
  let files : Source.Files := match k with
    | .find | .rfind => {
        texts := [("byte_search.vive", include_str "../../../std/byte_search.vive"),
          ("word_byte_lanes.vive", include_str "../../../std/word_byte_lanes.vive")]
        dependencies := ({} : Std.HashMap String (List String)).insert
          "byte_search.vive" ["word_byte_lanes.vive"]
      }
    | .finite => {texts := [("ieee_bits.vive", include_str "../../../std/ieee_bits.vive")]}
    | _ => {texts := [("byte_scans.vive", include_str "../../../std/byte_scans.vive")]}
  let graph ← Compiler.fromFiles files
  let root := k.root
  let some proc := graph.procs.find? (·.decl.name == root) | throw s!"missing scan kernel '{root}'"
  let inputs := proc.decl.args.zipIdx.filterMap fun (s,i) => if s.live then some i else none
  let l ← Lowering.prepare graph root "vv_scan_body_" false (inputs := some (({} : InputPlan).insert root inputs))
  let l := {l with emitters := l.emitters.map fun e => {e with libraryScans := false}}
  let defs ← WorkerBody.render l none (PreparedTables.empty.words l.graph) (fun _ => none) (fun _ => pure [])
  return String.intercalate "\n" (("#define vv_scan_body_entry " ++ l.toModule.symbol root) :: defs)

/-- Compile a selected library worker once per compiler process, sharing its
    result across exports. Unused kernels never enter the optimizer. -/
@[noinline] private def delayed (k : Kernel) : Thunk (Result String) :=
  Thunk.mk fun _ => compileKernel k

private def asciiKernel := delayed .ascii
private def equalKernel := delayed .equal
private def findKernel := delayed .find
private def rfindKernel := delayed .rfind
private def finiteKernel := delayed .finite

private def kernel : Kernel → Thunk (Result String)
  | .ascii => asciiKernel
  | .equal => equalKernel
  | .find => findKernel
  | .rfind => rfindKernel
  | .finite => finiteKernel

def kernelDefinitions (m : Module) (used : List Kernel) : Result (List String) :=
  used.mapM fun k => do
    return (← (kernel k).get).replace "vv_scan_body_" (k.stem m)

end Vive.Core.Native.Scan
