-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.FloatingHosted
import Vive.Compiler.RenderedFloating.Export
import Vive.Compiler.Correspondence.Conversion.Floating
import Vive.Compiler.Correspondence.Conversion.FromInteger
import Vive.Compiler.Correspondence.Conversion.Unsigned
import Vive.Compiler.ProofReport.Claims

/-!
# Reporting the guarantee of a complete mixed scalar public export

The public wrapper and its staged worker come from one emitted
product. The report identifies the input count, control preflight,
required IEEE primitives, optimizer path and termination evidence.
A recognized result formula supplies its mathematical postcondition.
The ordinary query uses the same export and optimized graph thunks
as its integer worker counterpart.
-/

namespace Vive.Compiler.Coverage

open Core ProofReport
open JsonOutput (Value encode)
open RenderedFloating.Export (Artifact)
open Correspondence.Conversion (Schema signed unsigned)

private def hasFormula (a : Artifact graph root action) (schema : Schema n) :=
  (schema.program? graph a.original).isSome

private def postconditions (a : Artifact graph root action) : List String × List String := Id.run do
  if a.call.arity == 1 && a.call.image.singleResult && a.call.image.primitives.any (· matches .ofInt _) then
    match Correspondence.Conversion.FromInteger.recover? graph a.original with
    | some (.declared p cast) =>
      return (["FromInteger.actual", "FromInteger.public_iff"],
        [s!"After admission every integer in {cast.domain.lo}..={cast.domain.hi} rounds once to nearest-even {p.spelling} and publishes its encoding"])
    | some (.encoding p cast) =>
      let signedLaw := if hasFormula a (signed p) then ["signed_iff"] else []
      return (["FromInteger.encoded_iff"] ++ signedLaw,
        [s!"After admission the wrapper reads the low {cast.rep.bits} input bits as {cast.rep.spelling} and rounds once to nearest-even {p.spelling}"])
    | none => pure ()
  for p in [IEEE.Precision.binary32, .binary64] do
    if hasFormula a (Correspondence.Conversion.Floating.sqrt p) then
      return (["square_root_iff"], [s!"With reference primitives, a {p.spelling}-width input publishes the nearest-even square root after admission. An oversized word refuses"])
    if hasFormula a (Correspondence.Conversion.Floating.fma p) then
      return (["fused_iff"], [s!"With reference primitives the {p.spelling} result rounds the exact product plus the addend once"])
    for op in [IEEE.Binary.add, .sub, .mul, .div] do
      if hasFormula a (Correspondence.Conversion.Floating.binary p op) then
        return (["binary_iff"], [s!"With reference primitives the result is the rounded {p.spelling} value of x {op.symbol} y"])
  if !a.call.adapter.strict then
    if let [src,dst] := a.original.decl.args then
      if let (.fp p,some d) := (src.ty,dst.ty.intDomain?) then
        if decide (Native.ScalarC.Workers.ValidDomain d) &&
            hasFormula a (Correspondence.Conversion.Truncation.schema p dst.ty d) then
          return (["truncated_iff"], [s!"The wrapper truncates a finite {p.spelling} input toward zero. It succeeds exactly when that integer lies in {d.lo}..={d.hi} and publishes it. Nonfinite inputs refuse"])
    for up in [false, true] do
      if hasFormula a (unsigned up) then
        let rounding := if up then "ceiling" else "truncation toward zero"
        return (["unsigned_iff"], [s!"Exactly the finite binary64 inputs in (−1, 2^64) succeed, publishing their {rounding}"])
  return ([], [])

private def renderFormula (q : CheckedProc) (p : IEEE.Precision) : Correspondence.Conversion.FloatTerm → Option String
  | .pattern (.input i) => q.decl.args[i]?.map (·.name)
  | .pattern (.lit n) => some s!"bits({n.toNat})"
  | .ofInt r term => do
    let i ← match term with
      | .input i => some i
      | .extend s (.input i) => if s == r then some i else none
      | _ => none
    let a ← q.decl.args[i]?
    let d ← a.ty.intDomain?
    let bits := if a.ty == .word then a.name else a.name ++ ".bits"
    let x := if d.rep == r then a.name else s!"{r.spelling}.from_bits({bits})"
    return s!"{p.spelling}({x})"
  | .neg x => do return s!"(-{← renderFormula q p x})"
  | .convert src x => do return s!"{p.spelling}({← renderFormula q src x})"
  | .sqrt x => do return s!"sqrt({← renderFormula q p x})"
  | .binary op x y => do return s!"({← renderFormula q p x} {op.symbol} {← renderFormula q p y})"
  | .fma x y z => do return s!"fma({← renderFormula q p x}, {← renderFormula q p y}, {← renderFormula q p z})"
  | _ => none

private def formula (a : Artifact graph root action) : List String × List String := Id.run do
  let some f := Correspondence.Conversion.Floating.recover? graph a.original a.call.arity | return ([], [])
  let form := renderFormula a.original f.precision f.formula
  let kind := match f.mode with | .words => "carried" | .typed => "direct"
  let names := [kind ++ "_iff", "source_" ++ kind] ++ if a.stable then ["public_" ++ kind] else []
  let detail := form.toList.map (fun s => s!"The source formula is {s} at {f.precision.spelling} precision")
  let claim := if a.stable then
      "An admitted host return respects nearest-even at each operation and the chosen payload of each arithmetic NaN"
    else "An admitted reference return respects nearest-even at each operation and the canonical arithmetic NaN"
  let guards := match f.mode with
    | .typed => []
    | .words => [s!"Each argument must fit in {f.precision.width} bits to return a result"]
  let source := "The source can produce every quiet NaN encoding at an invalid arithmetic result. Every other result has its reference bits"
  return (names, detail ++ [source, claim] ++ guards)

private def describe (a : Artifact graph root action) : Value :=
  let w := a.call.image
  let ops := (w.primitives.map C.Floating.Primitive.spelling).eraseDups
  let budget := w.budget?
  let forward := budget.isSome
  let strict := a.call.adapter.strict
  let checks := a.call.adapter.call.checks.length
  let flag := a.call.adapter.call.result == .boolean
  let common := !a.path.isDirect && !a.call.image.singleResult && a.common?.isSome
  let (more, claims) := postconditions a
  let (laws, details) := formula a
  let names := ["source_iff", "group_reference_required", "Behavior.refusal", if strict then "preflight" else "unguarded_iff"] ++
    (if flag then ["Behavior.boolean"] else []) ++
    (if checks == 0 then [] else ["range_test", "source_outside"]) ++
    (if a.stable then ["permitted_result"] else []) ++ (if a.stable && forward then ["forward_result"] else []) ++ more ++ laws ++ (if common then ["optimized_iff"] else [])
  let facts := [
    "The public C wrapper and its entire private call group parse from the same emitted unit",
    "On admission, the reference numerical primitives give exactly the selected source's terminating statuses and result bits",
    "The reference implementation satisfies the full IEEE primitive rounding contract",
    "A successful call writes its typed result bits to the destination. Refusal preserves all caller storage",
    if strict then "A failed IEEE control preflight returns before invoking the worker"
      else "The bit operations agree with the reference on any numerical host"] ++
    (if flag then ["Success publishes a Boolean result as zero or one in a uint64_t object"] else []) ++
    (if checks == 0 then [] else ["The declared integer intervals are checked before any worker call. An out-of-domain input preserves all caller storage"]) ++
    (if a.stable then ["Each admitted host return agrees with a permitted source execution, including any quiet arithmetic NaN"] else []) ++
    (if a.stable then budget.toList.map fun steps =>
      s!"Every legal invocation terminates within {steps.val} labeled worker steps, including calls and returns" else []) ++ claims ++ details ++
    (if common then ["The selected and optimized formulas have identical sets of permitted result bits and statuses"] else [])
  let assumptions := [
    "The arguments have their declared types, and the destination is a writable object of the declared carrier type",
    "The C toolchain implements the modeled operations, annotations, object layout and ABI"] ++
    (if strict then ["The runtime admission helper supplies the calling thread's control status"] else []) ++
    (if ops.isEmpty then [] else ["For the host refinement, the listed primitives use nearest-even rounding, gradual underflow and quiet arithmetic NaNs. The bitcasts preserve each encoding"])
  let base := proved (names.map ("ViveProofs.Exports.Floating." ++ ·)) facts assumptions
  let path := if a.path.isDirect then "direct" else "optimized"
  counted (withField base "comparison" (encode path))
    [("blocks", encode (w.members.map (·.pcs.length)).sum), ("workers", encode w.members.length), ("inputs", encode a.call.arity),
     ("guards", encode (checks + if strict then 1 else 0)), ("primitives", encode ops), ("forward", encode forward)]

def floatingExport? (graph : Checked) (q : CheckedProc) (public_ : Thunk (Result C.Export))
    (optimized : Thunk (Result Checked)) : Option Value := do
  guard (q.decl.args.any (·.ty == .boolean) || RenderedFloating.Group.usesFloating graph q)
  guard (q.decl.args.all (fun s => (Native.FloatingC.Flow.storage s.ty).isSome))
  if let some report := mixedPublic? graph q.decl.name public_ optimized then return report
  match RenderedFloating.Export.read graph q.decl.name public_.get optimized with
  | .ok a => return describe a
  | .error e =>
    guard (RenderedFloating.Group.hasSlots q)
    return unsupported graph q.decl.name none e

end Vive.Compiler.Coverage
