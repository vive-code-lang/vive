-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.RenderedFloating.Hosted.Optimized
import Vive.Compiler.ProofReport

/-!
# Matching mixed synchronous worker and public call results

When a floating group reaches a native service, the worker report
reads its private C definition, the provider adapter, and every
intervening mixed worker body. The export report also covers the
public definition and declared external prototypes.
-/

namespace Vive.Compiler.Coverage

open Core ProofReport
open JsonOutput (Value encode)

private def hasServices (p : Checked) := p.procs.any (fun q => q.decl.nativeLeaf.isSome)

private def providers (p : Checked) := p.procs.filterMap fun q =>
  match q.decl.nativeLeaf with | some (.external sym) => some sym | _ => none

private def numerical (p : Checked) := p.procs.filterMap fun q =>
  match q.decl.nativeLeaf with | some (.ambient _) => some q.decl.name | _ => none

private def describeMixed {source : Checked} {unit : C.TranslationUnit} (w : Native.FloatingC.Hosted.Image source name sym unit)
    (strict : Option Bool) (changed := false) : Value :=
  let ext := (providers source).eraseDups
  let numeric := numerical source
  let ops := (w.primitives.map C.Floating.Primitive.spelling).eraseDups
  let forward := decide w.Forward
  let worker := "ViveProofs.Renderer.Floating.Hosted."
  let export_ := "ViveProofs.Exports.Floating.Hosted."
  let family := if strict.isSome then export_ else worker
  let names := (if changed then [family ++ "optimized_iff",worker ++ "comparison",worker ++ "supplies_values"]
    else if strict.isSome then [export_ ++ "issued_iff",export_ ++ "refusal"]
    else [worker ++ "issued_iff",worker ++ "match_step"]) ++
    (if ops.isEmpty then [if changed then family ++ "optimized_bits" else if strict.isSome then export_ ++ "source_bits" else worker ++ "file_bits"] else []) ++
    (if forward then [worker ++ "bounded"] else [])
  let facts := ["The C worker and the selected source agree in both directions on every completed execution, including status, live arguments, and final service state"] ++
    (if changed then ["The optimizer certificate compares the reconstructed mixed graph to the selected source under the same numerical and word provider environment"] else []) ++
    (if numeric.isEmpty then [] else ["Ambient services compute the declared arithmetic or expressions and stage their results in the declared order"]) ++
    (if ext.isEmpty then [] else ["External calls use the same symbols, ordered word arguments and host responses"]) ++
    (if strict.isSome then ["The public C wrapper emits the source result on success and preserves the caller store on refusal"] else []) ++
    (if strict == some true then ["A failed control preflight preserves both the caller store and the host state"] else [])
  let assumptions := ["Arguments have their declared types and live positions",
      "C object layout, helper macros, calling conventions, compilation and machine execution realize the modeled C operations"] ++
    (if ops.isEmpty then [] else ["For ordinary floating instructions between calls the listed primitives return the reference encodings"]) ++
    (if numeric.isEmpty then [] else ["The host supplies the numerical and library operations under the declared ambient policies"]) ++
    (if ext.isEmpty then [] else ["Each word provider initializes the outputs specified for its chosen return status"]) ++
    (if strict.isSome then ["The public result pointer names a writable object of its declared type"] else []) ++
    (if strict == some true then ["The control helper supplies the current thread's admission result"] else [])
  let fields := [("workers",encode w.members.length),("blocks",encode (w.members.map (·.pcs.length)).sum),
    ("providers",encode ext),("ambient",encode numeric),("primitives",encode ops),("forward",encode forward),("optimized",encode changed)]
  let fields := if forward then ("budget",encode w.budget) :: fields else fields
  counted (proved names facts assumptions) fields

def mixedServices? (graph : Checked) (l : Native.Lowering) (name : String) : Option Value := do
  guard (hasServices graph)
  if let .ok direct := RenderedFloating.Hosted.inspect graph l name then return describeMixed direct.image none
  let cert ← (RenderedFloating.Hosted.compareWorker graph l name).toOption
  return describeMixed cert.artifact.image none true

def mixedPublic? (graph : Checked) (name : String) (output : Thunk (Result C.Export))
    (candidate : Thunk (Result Checked)) : Option Value := do
  guard (hasServices graph)
  let public_ := output.get
  if let .ok c := RenderedFloating.Hosted.readPublic graph name public_ then
    return describeMixed c.call.image (some c.call.adapter.strict)
  let unit ← public_.toOption
  let g ← candidate.get.toOption
  let c ← (RenderedFloating.Hosted.comparePublic graph g name (.ok unit)).toOption
  return describeMixed c.artifact.call.image (some c.artifact.call.adapter.strict) true

end Vive.Compiler.Coverage
