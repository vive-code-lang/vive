-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.RenderedFloating.Hosted
import Vive.Compiler.RenderedFloating.Hosted.Export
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
    (strict : Option Bool) : Value :=
  let ext := (providers source).eraseDups
  let numeric := numerical source
  let ops := (w.primitives.map C.Floating.Primitive.spelling).eraseDups
  let forward := decide w.Forward
  let worker := "ViveProofs.Renderer.Floating.Hosted."
  let export_ := "ViveProofs.Exports.Floating.Hosted."
  let names := (if strict.isSome then [export_ ++ "issued_iff",export_ ++ "refusal"]
    else [worker ++ "issued_iff",worker ++ "match_step"]) ++
    (if ops.isEmpty then [if strict.isSome then export_ ++ "source_bits" else worker ++ "file_bits"] else []) ++
    (if forward then [worker ++ "bounded"] else [])
  let facts := ["The C worker and the selected source agree in both directions on every completed execution, including status, live arguments, and final service state"] ++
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
    ("providers",encode ext),("ambient",encode numeric),("primitives",encode ops),("forward",encode forward),("optimized",encode false)]
  let fields := if forward then ("budget",encode w.budget) :: fields else fields
  counted (proved names facts assumptions) fields

def mixedServices? (graph : Checked) (l : Native.Lowering) (name : String) : Option Value := do
  guard (hasServices graph)
  let cert ← (RenderedFloating.Hosted.inspect graph l name).toOption
  return describeMixed cert.image none

def mixedPublic? (graph : Checked) (name : String) (output : Thunk (Result C.Export)) : Option Value := do
  guard (hasServices graph)
  let cert ← (RenderedFloating.Hosted.readPublic graph name output.get).toOption
  return describeMixed cert.call.image (some cert.call.adapter.strict)

end Vive.Compiler.Coverage
