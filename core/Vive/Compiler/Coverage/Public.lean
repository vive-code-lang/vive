-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Profiles
import Vive.Compiler.Coverage.Tuple
import Vive.Compiler.Coverage.WordServices
import Vive.Compiler.Coverage.RenderedAggregates
import Vive.Compiler.Coverage.ObjectExports
import Vive.Compiler.Coverage.FloatingPublic
import Vive.Compiler.ProofReport.Claims
import Vive.Core.Typing
import Vive.Core.Native.ScalarC.Export

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

def publicRequest : Rendered.Request := {symbol := "vive_entry"}

/-- Share the export and its candidate lowering under one optimizer selection. -/
structure Products where
  lowering : Thunk (Result Native.Lowering)
  external : Thunk (Result C.Export)
  request : Rendered.Request := publicRequest

def products (input graph : Checked) (root : String) (options : Optimizer.Options := {}) : Products :=
  let request := {publicRequest with options.optimizer := options}
  { lowering := Thunk.mk fun _ => Native.Lowering.prepare graph root "" false (boundary := .host) (options := options)
    external := Thunk.mk fun _ => request.emit input root
    request }

private def publicReport (mode : Rendered.Groups.Mode) (checked : Rendered.Artifact p name action mode.family) (method : Option Variant) : Value :=
  let fused := mode.width > 1
  let guarantee := if !fused && checked.path.isDirect && method.isNone then
      "On valid inputs the C function and the selected Reference graph agree at every worker block budget"
    else
      "On valid inputs the C function and selected Reference graph have the same terminating statuses and result bits"
  let thms := match method with
    | some v => v.wrapperClaims
    | none => if fused then ["ViveProofs.Exports.preflight_correct","ViveProofs.Exports.behavior_within","ViveProofs.Exports.Artifact.within_iff"] else
      ["ViveProofs.Exports.preflight_correct", "ViveProofs.Exports.behavior", "ViveProofs.Exports.answers_iff"]
  let cost := if fused then [s!"On valid inputs a worker budget of n agrees with a typed graph budget between n and {mode.width}n"] else []
  let b := proved thms
    (["The public function and all reached scalar workers parse from the same emitted C unit",
     "Input guards admit exactly the declared domains and refuse before invoking the worker",
     guarantee,
     "A successful call writes the result through the output pointer. Refusal preserves the caller store"] ++ cost)
    ["C integer parameters after conversion, and a valid writable pointer of the declared result type",
     "32-bit C int, exact-width two's-complement types, signed __int128, arithmetic signed right shift and GCC/Clang overflow builtins",
     "Synchronous scalar calls, separate pointer objects, no pointer escape and sufficient call-stack space",
     "The C toolchain implements the modeled operations, headers, macros and function attributes"]
  let comparison := workerComparison mode (if method.isSome then "target profiles" else if checked.path.isDirect then "direct" else "optimized")
  let report := withField b "comparison" (encode comparison)
  counted report [("blocks", encode checked.call.image.certificate.blockCount),
    ("workers", encode checked.call.image.certificate.workerCount),
    ("inputs", encode checked.call.inputs.length), ("guards", encode checked.call.adapter.checks.length)]

/-- Query concrete public definitions with numerical parameters and
    a status, one result or several word results. The reader reports the first gap in
    the chosen worker or the actual exported definition. -/
def renderedExport (input graph : Checked) (q : CheckedProc) (types : Typing.CheckResult graph q.decl.name)
    (units := products input graph q.decl.name) : Option Value := do
  let d := q.decl
  guard (!d.isPrivate && !d.isMethod && d.params.isEmpty && d.nativeLeaf.isNone)
  if let some r := objectExport? graph q units.external units.request then return r
  if let some r := aggregateExport? graph q units.lowering units.external then return r
  let width := d.args.countP (!·.live)
  if width != 1 && d.args.all (fun a => a.ty == .word) then
    if let some r := mixedTuple? graph q units.external units.lowering then return r
    let schema := ValueABI.Rendered.Schema.framed (d.args.length-width) width
    let ordinary := tupleReport graph d.name schema types units.lowering.get units.external
    return localReport q graph units.lowering.get units.external ordinary
  guard (width == 1)
  let plan := Rendered.Candidate.from units.lowering
  if let some owned := managed? (.framed (d.args.length-1) 1) graph d.name plan units.external then return owned
  if let some result := floatingExport? graph q units.external plan.graph then return result
  guard (d.args.all (·.ty.intDomain?.isSome))
  if let some (pc, why) := Native.ScalarC.Workers.outside? q true then
    return unsupported graph d.name pc why
  let code := units.external.get
  if code.toOption.any (C.Scalar.Preprocessor.sensitive ·.unit) then
    if let .ok cold := Rendered.readArtifact graph d.name (Rendered.Target.output false code) plan.graph types plan.choices then
      if let some method := Variant.find? (fun strategy => (Rendered.Profiles.second strategy cold).isOk) then
        return publicReport .single cold (some method)
  match Rendered.readArtifact graph d.name code plan.graph types plan.choices with
  | .ok checked => return publicReport .single checked none
  | .error why =>
    if let some mode := Rendered.Groups.Mode.fused? (plan.graph.get.toOption.getD graph) then
      if let .ok checked := Rendered.readArtifact graph d.name code plan.graph types plan.choices mode then
        return publicReport mode checked none
    return unsupported graph d.name none why

end Vive.Compiler.Coverage
