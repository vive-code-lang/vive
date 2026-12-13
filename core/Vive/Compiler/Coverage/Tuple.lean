-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport.Claims
import Vive.Core.Typing
import Vive.Compiler.Coverage.Managed
import Vive.Compiler.ValueABI.Rendered.Profiles

/-! Query the actual emitted worker and its public tuple adapter. -/
namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)
open ValueABI.Rendered (Call Schema Witness)
open Rendered.Groups (Mode)

private def describe (call : Call schema graph root style action mode)
    (comparison : String) (result : Value) :=
  let report := withField result "comparison" (encode comparison)
  let certificate := call.body.image.certificate
  counted report [("blocks",encode certificate.blockCount),("workers",encode certificate.workerCount),
    ("inputWords",encode schema.arity),("resultWords",encode schema.width),
    ("destinationChecks",encode call.public_.adapter.ranges.length),("instructionsPerBlock",encode mode.width)]

private def renderGap (lowered : Checked) (root why : String) : Value := Id.run do
  if let some proc := lowered.findProc? root then
    if let some (pc,reason) := Native.ScalarC.Workers.outside? proc then
      return unsupported lowered root pc (reason ++ ". " ++ why)
  return unsupported lowered root none why

private def claims := ["The public word wrapper and its called workers parse from the same emitted translation unit",
    "For multiple result pointers the wrapper checks each eight-byte extent and rejects every overlap before calling the worker",
    "Success delivers all initialized result words in order. Refusal preserves every caller cell"]

private def assumptions := ["The default external C export with pointer results",
    "Live writable caller objects, disjoint automatic storage, 64-bit byte addresses and the modeled range helpers",
    "32-bit C int, exact-width two’s-complement types, signed __int128, arithmetic signed right shift and GCC/Clang overflow builtins",
    "The C toolchain implements the modeled operations, headers, macros and function attributes"]

private def statusReport (call : Call schema graph root false action mode) (comparison : String) : Value :=
  let names := if comparison == "profiles" then ["selected_iff","selected_defined"] else ["status_iff","defined"]
  describe call comparison (proved (names.map ("ViveProofs.ABI.StatusOnly." ++ ·))
    ["The emitted C function returns exactly the bool status of the original selected procedure, allowing different execution budgets",
     "Success and refusal preserve the entire caller store. The call is defined at every finite budget"]
    ["C inputs are unsigned 64-bit words. Private automatic objects are disjoint and calls are synchronous",
     "The C toolchain implements the modeled operations, headers, macros and function attributes"])

private def profileReport {schema : Schema} (w : ValueABI.Rendered.Profiled schema source root false action mode) : Value :=
  if schema.width == 0 then statusReport w.cold.call "profiles" else
  let claims := claims ++ ["The public function and its worker resolve by name in either preprocessed unit",
    "Terminating C calls and the original graph agree on status and all outputs in both profiles, allowing different budgets"]
  let proofs := ["source_to_c","c_to_source","returns","defined","invalid_destination"]
  describe w.cold.call "profiles" (proved (proofs.map ("ViveProofs.ABI.Tuple.Profiles." ++ ·)) claims assumptions)

def workerComparison (mode : Mode) (base : String) :=
  match mode with
  | .single => base
  | .paired => "paired"
  | .tables _ => "optimized"

private def report {schema : Schema} (w : Witness schema source target root false action mode) : Value :=
  let fused := mode.width > 1
  let claims := if fused then claims ++ [s!"Each C worker budget of n agrees with a typed worker budget between n and {mode.width}n"] else
    claims ++ ["The typed worker and its public C call agree at every worker block budget"]
  let proofs := ["ViveProofs.ABI.Tuple.definitions","ViveProofs.ABI.Tuple.invalid_destination",
    if fused then "ViveProofs.ABI.Tuple.direct_within" else "ViveProofs.ABI.Tuple.direct"]
  match w with
  | .direct call =>
    if schema.width == 0 then statusReport call "direct" else
    describe call (workerComparison mode "direct") (proved proofs
      (claims ++ ["The checked worker is the selected Reference procedure"]) assumptions)
  | .optimized code _ =>
    if schema.width == 0 then statusReport code.call "optimized" else
    describe code.call (workerComparison mode "optimized")
      (proved (proofs ++ ["ViveProofs.ABI.Tuple.source_to_c","ViveProofs.ABI.Tuple.c_to_source"])
        (claims ++ ["Terminating calls in the selected Reference graph and emitted C agree on status and every result word, allowing different budgets"]) assumptions)
  | .intermediate code why =>
    describe code.call "lowered" (withField (unsupported source why.procedure why.pc why.reason) "established" (proved proofs claims assumptions))

def tupleReport (graph : Checked) (root : String) (schema : Schema) (types : Typing.CheckResult graph root)
    (lowering : Result Native.Lowering) (external : Thunk (Result C.Export)) : Value := Id.run do
  match lowering with
  | .error why => return unsupported graph root none why
  | .ok l =>
    if let some owned := managed? schema graph root (Rendered.Candidate.from (Thunk.mk fun _ => .ok l)) external then
      return owned
    let action := external.get
    if action.toOption.any (C.Scalar.Preprocessor.sensitive ·.unit) then
      let both := fun mode => ValueABI.Rendered.profiled schema graph l.graph root false action types mode (Optimization.choices l)
      if let .ok w := both .single then return profileReport w
      if let some mode := Mode.fused? l.graph then
        if let .ok w := both mode then return profileReport w
    let read := fun mode => ValueABI.Rendered.verify schema graph l.graph root false action types mode (Optimization.choices l)
    match read .single with
    | .ok w => return report w
    | .error why =>
      if let some mode := Mode.fused? l.graph then
        if let .ok w := read mode then return report w
      return renderGap l.graph root why

end Vive.Compiler.Coverage
