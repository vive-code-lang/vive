-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Compiler.Rendered.Groups
import Vive.Compiler.Rendered.Hosted
import Vive.Compiler.Coverage.RenderedFloating

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

private def target := [
  "Initially present declared inputs. Distinct writable integer objects whose initialized values match live Core slots",
  "32-bit C int, exact-width two's-complement types, signed __int128, arithmetic signed right shift and GCC/Clang overflow builtins",
  "Active zero-count helpers on LP64 implement the bit scans (Header.Counters.inspect checks the runtime bodies)",
  "Active selection helpers, if used, implement their word contracts (Header.Selection.inspect checks the runtime bodies)",
  "The active word product helper, if used, returns both halves of the full product (Header.Product.inspect checks either body)",
  "Standard headers and macros, valid pointer parameters and their restrict contracts",
  "The C frontend's interpretation of this fragment, caller ABI, C compilation and machine execution remain trusted"]

private def execution := [
  "The entire emitted C worker definition parses and executes in the scalar C model",
  "For every instruction fuel its execution avoids modeled undefined operations"]

private def completed := [
  "Every completed original Reference run has a matching C return and conversely",
  "The status and public parameter values agree. Private locals and fuel may differ"]

private def original := "Ordinary Reference execution with typed arguments and the closed provider"

private def stack := [
  "Synchronous calls with private scalar storage, separate pointer arguments and no pointer escape",
  "The C implementation supplies a call stack for the execution depth"]

private def groupCounts (members : List (Native.ScalarC.Group.Member p definitions)) :=
  [("blocks",encode ((members.map (·.pcs.length)).sum)),("workers",encode members.length),("optimized",encode true)]

private def providers (l : Native.Lowering) :=
  (l.workerFrames.filterMap fun f => match f.proc.decl.nativeLeaf with
    | some (.external symbol) => some symbol
    | _ => none).eraseDups

private def hosted (graph : Checked) (l : Native.Lowering) (root : String) (symbols : List String) : Value :=
  match Rendered.Hosted.verify graph l root with
  | .error why => unsupported graph root none why
  | .ok checked =>
    let body := proved
      ["ViveProofs.Renderer.Hosted.source_to_c","ViveProofs.Renderer.Hosted.c_to_source",
       "ViveProofs.Renderer.Hosted.defined","ViveProofs.Renderer.Hosted.status_iff"]
      ["Completed runs of the source with its provider oracle and the emitted C group correspond both ways",
       "Each external adapter captures ordered inputs and publishes exactly the stages promised by the returned status",
       "Status, live scalar parameters and final host state agree. Every C prefix avoids modeled undefined operations"]
      (["Typed inputs and a shared synchronous external word service",
        "The host initializes the stages promised by its selected exit, preserving managed heap objects",
        "Host implementation, external declarations, linkage and normal return without unwinding"] ++ stack ++ target)
    let b := withField body "providerSymbols" (encode symbols)
    counted b (groupCounts checked.checked.chain.image.members)

private def groupResult (checked : Rendered.Groups.Issued graph l root mode) : Value :=
  let (agreement,steps) := match mode with
    | .single => ("ViveProofs.Renderer.Groups.validated_result",[])
    | .paired => ("ViveProofs.Renderer.Product.validated_result",
      ["Every C budget n agrees with a budget between n and 2n in the typed graph. A paired product combines two instructions"])
  let body := proved
    ["ViveProofs.Renderer.Groups.source_to_c","ViveProofs.Renderer.Groups.c_to_source",
     "ViveProofs.Renderer.Groups.defined",agreement]
    (execution ++ completed ++ steps ++ ["Each direct call resolves to a parsed definition in the same unit",
      "Borrowed cells return to the caller on both exits. Each retained value argument is proved unchanged"])
    ([original] ++ stack ++ target)
  counted body (groupCounts checked.chain.image.members)

private def paired (graph : Checked) (l : Native.Lowering) (root why : String) : Value :=
  if l.graph.procs.any Native.ScalarC.Product.hasPair then
    match Rendered.Groups.verify graph l root .paired with
    | .error detail => unsupported graph root none detail
    | .ok checked => groupResult checked
  else unsupported graph root none why

private def group (graph : Checked) (l : Native.Lowering) (root : String) : Value :=
  match Rendered.Groups.verify graph l root with
  | .error why => paired graph l root why
  | .ok checked => groupResult checked

/-- Compare the original specialized source graph to the complete
    emitted worker, either directly or using an optimization certificate. -/
def renderedWorker (graph : Checked) (l : Native.Lowering) (root : String) : Value := Id.run do
  if let some report := renderedFloating? graph l root then return report
  let outside := fun (g : Checked) => (g.findProc? root).bind (Native.ScalarC.Workers.outside? · true)
  if let some (pc,why) := outside graph then
    if (outside l.graph).isSome then return unsupported graph root pc why
  if (l.graph.findProc? root).any Native.ScalarC.Workers.hasCalls then
    let symbols := providers l
    if symbols.isEmpty then return group graph l root
    return hosted graph l root symbols
  match Rendered.verify graph l root with
  | .error why => return paired graph l root why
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
