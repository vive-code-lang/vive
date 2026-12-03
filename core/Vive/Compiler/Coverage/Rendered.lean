-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Compiler.Rendered.Groups
import Vive.Compiler.Coverage.RenderedFloating

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

private def target := [
  "Initially present declared inputs. Distinct writable integer objects whose initialized values match live Core slots",
  "32-bit C int, exact-width two's-complement types, signed __int128, arithmetic signed right shift and GCC/Clang overflow builtins",
  "Active zero-count helpers on LP64 implement the bit scans (Header.Counters.inspect checks the runtime bodies)",
  "Active selection helpers, if used, implement their word contracts (Header.Selection.inspect checks the runtime bodies)",
  "Standard headers and macros, valid pointer parameters and their restrict contracts",
  "The C frontend's interpretation of this fragment, caller ABI, C compilation and machine execution remain trusted"]

private def execution := [
  "The entire emitted C worker definition parses and executes in the scalar C model",
  "For every instruction fuel its execution avoids modeled undefined operations"]

private def completed := [
  "Every completed original Reference run has a matching C return and conversely",
  "The status and public parameter values agree. Private locals and fuel may differ"]

private def original := "Ordinary Reference execution with typed arguments and the closed provider"

private def group (graph : Checked) (l : Native.Lowering) (root : String) : Value :=
  match Rendered.Groups.verify graph l root with
  | .error why => unsupported graph root none why
  | .ok checked =>
    let body := proved
      ["ViveProofs.Renderer.Groups.source_to_c","ViveProofs.Renderer.Groups.c_to_source",
       "ViveProofs.Renderer.Groups.defined","ViveProofs.Renderer.Groups.validated_result"]
      (execution ++ completed ++ ["Each direct call resolves to a parsed definition in the same unit",
        "Borrowed cells return to the caller on both exits. Each retained value argument is proved unchanged"])
      ([original, "Synchronous calls with private scalar storage, separate pointer arguments and no pointer escape",
        "The C implementation supplies a call stack for the execution depth"] ++ target)
    let members := checked.chain.image.members
    counted body [("blocks",encode ((members.map (·.pcs.length)).sum)),("workers",encode members.length),
      ("optimized",encode true)]

/-- Compare the original specialized source graph to the complete
    emitted worker, either directly or using an optimization certificate. -/
def renderedWorker (graph : Checked) (l : Native.Lowering) (root : String) : Value := Id.run do
  if let some report := renderedFloating? graph l root then return report
  let outside := fun (g : Checked) => (g.findProc? root).bind (Native.ScalarC.Workers.outside? · true)
  if let some (pc,why) := outside graph then
    if (outside l.graph).isSome then return unsupported graph root pc why
  if (l.graph.findProc? root).any Native.ScalarC.Workers.hasCalls then return group graph l root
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
      (execution ++ completed)
      (original :: target)
    let layout := checked.chain.image.certificate
    return counted body [("blocks",encode layout.pcs.length),("optimized",encode true),
      ("narrowedLocals",encode layout.narrowed)]

end Vive.Compiler.Coverage
