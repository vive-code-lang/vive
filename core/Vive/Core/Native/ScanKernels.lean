-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Elab.Term
import Vive.Compiler.Load
import Vive.Core.Native.Prepare
import Vive.Core.Native.WorkerBody
import Vive.Core.Tabulate

namespace Vive.Core.Native.Scan

private def compileKernel (k : Kernel) : Result String := do
  let source := match k with
    | .find | .rfind => include_str "../../../std/byte_search.vive"
    | .finite => include_str "../../../std/ieee_bits.vive"
    | _ => include_str "../../../std/byte_scans.vive"
  let graph ← Compiler.fromSource source
  let root := k.root
  let some proc := graph.procs.find? (·.decl.name == root) | throw s!"missing scan kernel '{root}'"
  let inputs := proc.decl.args.zipIdx.filterMap fun (s,i) => if s.live then some i else none
  let l ← Lowering.prepare graph root "vv_scan_body_" false (inputs := some (({} : InputPlan).insert root inputs))
  let l := {l with emitters := l.emitters.map fun e => {e with libraryScans := false}}
  let defs ← WorkerBody.render l none (PreparedTables.empty.words l.graph) (fun _ => none) (fun _ => [])
  return String.intercalate "\n" (("#define vv_scan_body_entry " ++ l.toModule.symbol root) :: defs)

-- Compile the library when building Vive itself. Each user export only links its selected kernels.
elab "scanSource%" family:ident : term => do
  let some k := [Kernel.ascii, .equal, .find, .rfind, .finite].find? (·.root == family.getId.toString)
    | throwError "unknown scan kernel {family}"
  match compileKernel k with
  | .ok source => return Lean.mkStrLit source
  | .error message => throwError "could not compile scan kernel {family}: {message}"

private def kernelSource : Kernel → String
  | .ascii => scanSource% ascii_prefix_length
  | .equal => scanSource% byte_common_prefix
  | .find => scanSource% byte_find
  | .rfind => scanSource% byte_rfind
  | .finite => scanSource% f32_view_finite

def kernelDefinitions (m : Module) (used : List Kernel) : List String :=
  used.map fun k => (kernelSource k).replace "vv_scan_body_" (k.stem m)

end Vive.Core.Native.Scan
