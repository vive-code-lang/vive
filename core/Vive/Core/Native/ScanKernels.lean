-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveScanSources
import Vive.Compiler.Check
import Vive.Core.Native.Prepare
import Vive.Core.Native.WorkerBody
import Vive.Core.Tabulate
import Vive.Source.Embedded

namespace Vive.Core.Native.Scan

private def compileKernel (k : Kernel) (graph : Checked) : Result (List String) := do
  let root := k.root
  let proc ← graph.entry root
  let inputs := proc.decl.args.zipIdx.filterMap fun (s,i) => if s.live then some i else none
  let l ← Lowering.prepare graph root "vv_scan_body_" false (separate := true) (inputs := some (.ofList [(root,inputs)]))
  let m := {l.toModule with localSymbols := l.localSymbols.set! (l.toModule.procedureId root) "vv_rt_scan_body_entry"}
  let l : Lowering := {toModule := m, workerFrames := l.workerFrames, libraryScans := false}
  let defs ← WorkerBody.render (l.planWorkers (PreparedTables.empty.words l.graph) (fun _ => none)) none (fun _ => pure [])
  return (String.intercalate "\n" defs).splitOn "vv_rt_scan_body_"

-- Render bundled scans at elaboration. Closed-term extraction would also
-- run their library checks at executable startup.
set_option compiler.extract_closed false in
private def workers : Lean.MacroM (Lean.TSyntax `term) := do
  let check {α : Type} (result : Result α) : Lean.MacroM α :=
    match result with
    | .error e => Lean.Macro.throwError e
    | .ok x => pure x
  let library (texts : Source.Texts) := check do Compiler.fromFiles (← Source.Files.embedded texts)
  let scans ← library [("byte_scans.vive", Sources.byteScans)]
  let search ← library [("byte_search.vive", Sources.byteSearch), ("word_byte_lanes.vive", Sources.wordByteLanes)]
  let floating ← library [("ieee_bits.vive", Sources.ieeeBits), ("ieee_formats.vive", Sources.ieeeFormats)]
  let emit k graph := Lean.quote <$> check (compileKernel k graph)
  `(fun
    | .ascii => $(← emit .ascii scans)
    | .equal => $(← emit .equal scans)
    | .find => $(← emit .find search)
    | .rfind => $(← emit .rfind search)
    | .finite => $(← emit .finite floating))

local macro "scanKernels%" : term => workers

private def kernel : Kernel → List String := scanKernels%

def kernelDefinitions (m : Module) (used : List Kernel) : Result (List String) :=
  pure <| used.map fun k => String.intercalate (k.stem m) (kernel k)

end Vive.Core.Native.Scan
