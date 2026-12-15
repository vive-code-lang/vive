-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport.Claims
import Vive.Compiler.Rendered.Groups
import Vive.Compiler.Coverage.Views
import Vive.Compiler.Rendered.Motion
import Vive.Compiler.Coverage.ObjectWorkers
import Vive.Compiler.Coverage.RenderedFloating
import Vive.Compiler.Coverage.RenderedAggregates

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

private def external := [
  "Typed inputs and a shared synchronous external word service",
  "The host initializes the stages promised by its selected exit, preserving managed heap objects",
  "Host implementation, external declarations, linkage and normal return without unwinding"]

private def providerAdapter? (graph : Checked) (l : Native.Lowering) (root : String)
    (product : Thunk (Result (Rendered.Emitted l))) : Option Value := do
  let some (.external _) := (← graph.findProc? root).decl.nativeLeaf | none
  let u ← product.get.toOption
  let a ← (Native.ScalarC.Hosted.inspect (Native.ScalarC.Hosted.catalog graph)
    graph u.unit.definitions root (l.toModule.symbol root)).toOption
  let report := proved
    ["ViveProofs.Renderer.Hosted.requested","ViveProofs.Renderer.Hosted.inspected","ViveProofs.Renderer.Hosted.adapter_step_iff"]
    ["The C adapter for this external declaration requests the named provider with the ordered Reference inputs",
     "A supplied reply determines the status and the live words committed on that exit"]
    (external ++ stack)
  return withField report "providerSymbols" (encode [a.handler.symbol])

private def variants? (graph : Checked) (l : Native.Lowering) (name : String)
    (code : Result (Rendered.Emitted l)) : Option Value := do
  let raw ← code.toOption
  guard (C.Scalar.Preprocessor.sensitive raw.unit)
  let symbols := providers l
  let (bounds,assumptions) ← if symbols.isEmpty then do
      let cold ← (Rendered.Target.group false graph l name code).toOption
      guard (Rendered.Motion.pair cold).isOk
      pure (groupCounts cold.proof.image.members,[original])
    else do
      let cold ← (Rendered.Target.hosted false graph l name code).toOption
      guard (Rendered.Motion.pair cold).isOk
      pure (groupCounts cold.proof.chain.image.members,external)
  let service := if symbols.isEmpty then "closed_" else "hosted_"
  let claims := ["to_c","to_source","defined"].map fun s => "ViveProofs.Renderer.Motion." ++ service ++ s
  let report := proved claims
    ["The selected source and physical C calls have the same terminating statuses, public parameters and host state",
     "Both outcomes of the optimization directive are checked, including all reached loop bodies",
     "Each C execution prefix avoids modeled undefined operations"]
    (["Worker storage is allocated from its C declarations, with each incoming word parameter initialized in range"] ++ assumptions ++ stack ++ target)
  let report := if symbols.isEmpty then report else withField report "providerSymbols" (encode symbols)
  return counted report (bounds ++ [("targetProfiles",encode 2)])

private def hosted (graph : Checked) (l : Native.Lowering) (root : String) (symbols : List String)
    (product : Result (Rendered.Emitted l)) : Value :=
  match Rendered.Hosted.verify graph l root product with
  | .error why => unsupported graph root none why
  | .ok checked =>
    let body := proved
      ["ViveProofs.Renderer.Hosted.source_to_c","ViveProofs.Renderer.Hosted.c_to_source",
       "ViveProofs.Renderer.Hosted.defined","ViveProofs.Renderer.Hosted.status_iff"]
      ["Completed runs of the source with its provider oracle and the emitted C group correspond both ways",
       "Each external adapter captures ordered inputs and publishes exactly the stages promised by the returned status",
       "Status, live scalar parameters and final host state agree. Every C prefix avoids modeled undefined operations"]
      (external ++ stack ++ target)
    let b := withField body "providerSymbols" (encode symbols)
    counted b (groupCounts checked.checked.chain.image.members)

private def groupResult (checked : Rendered.Groups.Issued graph l root mode) : Value :=
  let (agreement,steps) := match mode with
    | .single => ("ViveProofs.Renderer.Groups.validated_result",[])
    | .paired => ("ViveProofs.Renderer.Product.validated_result",
      ["Every C budget n agrees with a budget between n and 2n in the typed graph. A paired product combines two instructions"])
    | .tables size => ("ViveProofs.Renderer.ResultTables.validated_result",
      [s!"Every C budget n agrees with a budget between n and {max 2 size}n in the typed graph. A table lookup can combine comparisons and writes"])
  let body := proved
    ["ViveProofs.Renderer.Groups.source_to_c","ViveProofs.Renderer.Groups.c_to_source",
     "ViveProofs.Renderer.Groups.defined",agreement]
    (execution ++ completed ++ steps ++ ["Each direct call resolves to a parsed definition in the same unit",
      "Borrowed cells return to the caller on both exits. Each retained value argument is proved unchanged"])
    ([original] ++ stack ++ target)
  counted body (groupCounts checked.chain.image.members)

private def regions (graph : Checked) (l : Native.Lowering) (root why : String)
    (code : Result (Rendered.Emitted l)) : Value :=
  match Rendered.Groups.Mode.fused? l.graph with
  | none => unsupported graph root none why
  | some choice => match Rendered.Groups.verify graph l root choice code with
    | .error detail => unsupported graph root none detail
    | .ok checked => groupResult checked

private def group (graph : Checked) (l : Native.Lowering) (root : String)
    (code : Result (Rendered.Emitted l)) : Value :=
  match Rendered.Groups.verify graph l root .single code with
  | .error why => match repeatedWorker? graph l root code with
    | some report => report
    | none => regions graph l root why code
  | .ok checked => groupResult checked

/-- Compare the original specialized source graph to the complete
    emitted worker, either directly or using an optimization certificate. -/
def renderedWorker (graph : Checked) (l : Native.Lowering) (root : String)
    (product : Thunk (Result (Rendered.Emitted l))) (types : Typing.CheckResult graph root) : Value := Id.run do
  if let some report := renderedObjectWorker? graph l root product then return report
  if let some report := renderedFloating? graph l root product then return report
  if let some report := renderedAggregate? graph l root product (Thunk.mk fun _ => providers l) then return report
  let outside := fun (g : Checked) => (g.findProc? root).bind (Native.ScalarC.Workers.outside? · true)
  if let some (pc,why) := outside graph then
    if (outside l.graph).isSome then
      if let some report := providerAdapter? graph l root product then return report
      if let some report := viewWorker? graph l root types product then return report
      if let some report := renderedDescriptorWorker? graph l root product then return report
      return unsupported graph root pc why
  let code := product.get
  if let some paired := variants? graph l root code then return paired
  if (l.graph.findProc? root).any Native.ScalarC.Workers.hasCalls then
    let symbols := providers l
    if symbols.isEmpty then return group graph l root code
    return hosted graph l root symbols code
  match Rendered.verify graph l root code types with
  | .error why => return regions graph l root why code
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
