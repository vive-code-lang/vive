-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.RenderedFloating.Hosted.TupleProduct
import Vive.Compiler.ProofReport.Claims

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

private inductive Boundary where
  | worker
  | single (strict : Bool)
  | tuple (inputs outputs : Nat) (byValue strict : Bool)

private def Boundary.strict : Boundary → Bool
  | .worker => false
  | .single check | .tuple _ _ _ check => check

private def theorems (b : Boundary) (changed raw forward : Bool) :=
  let worker := "ViveProofs.Renderer.Floating.Hosted."
  let scalar := "ViveProofs.Exports.Floating.Hosted."
  let tuple := "ViveProofs.Exports.Floating.Tuple."
  let (folder,names,last) := match b,changed with
    | .worker,false => (worker,["issued_iff","match_step"],"file_bits")
    | .worker,true => (worker,["optimized_iff"],"optimized_bits")
    | .single _,false => (scalar,["issued_iff","refusal"],"source_bits")
    | .single _,true => (scalar,["optimized_iff"],"optimized_bits")
    | .tuple _ _ _ check,_ => (tuple,["artifact_iff","ranges","delivery"] ++ (if check then ["controlled_iff","rejected_iff"] else []),"source_bits")
  names.map (folder ++ ·) ++
    (if changed then [worker ++ "comparison",worker ++ "supplies_values"] else []) ++
    (if raw then [folder ++ last] else []) ++
    (if forward then [worker ++ "bounded"] else [])

private def publicationFacts : Boundary → List String
  | .worker => []
  | .single _ => ["The public C wrapper emits the source result on success and preserves the caller store on refusal"]
  | .tuple _ 0 _ _ => ["The public C wrapper returns the same status and final service state and preserves the caller store"]
  | .tuple _ _ true _ => ["The public C wrapper returns the declared result words in field order, with zeroed fields on refusal"]
  | .tuple _ _ false _ =>
    ["The public result pointer checks enforce the declared disjoint output ranges and precede all service calls",
     "Success writes each declared result word to its supplied address and preserves every other cell",
     "Refusal preserves every caller cell"]

private def publicationPremises : Boundary → List String
  | .single _ => ["The public result pointer names a writable object of its declared type"]
  | .tuple _ (_+1) false _ => ["The admitted public result pointers name writable word objects"]
  | _ => []

private def parameters : Boundary → List (String × Value)
  | .tuple inputs outputs style _ => [("inputs",encode inputs),("outputs",encode outputs),("byValue",encode style)]
  | _ => []

private def describeMixed {source : Checked} {unit : C.TranslationUnit} (w : Native.FloatingC.Hosted.Image source name sym unit)
    (mode : Boundary) (changed := false) : Value :=
  let ext := (providers source).eraseDups
  let numeric := numerical source
  let ops := (w.primitives.map C.Floating.Primitive.spelling).eraseDups
  let budget := w.budget?
  let forward := budget.isSome
  let protectedCalls := !ext.isEmpty && !ops.isEmpty
  let names := theorems mode changed ops.isEmpty forward ++
    if protectedCalls then ["ViveProofs.Renderer.Floating.Hosted.guarded_words"] else []
  let facts := ["The C worker and the selected source agree in both directions on every completed execution, including status, live arguments, and final service state"] ++
    (if changed then ["The optimizer certificate compares the reconstructed mixed graph to the selected source under the same numerical and word provider environment"] else []) ++
    (if numeric.isEmpty then [] else ["Ambient services compute the declared arithmetic or expressions and stage their results in the declared order"]) ++
    (if ext.isEmpty then [] else ["External calls use the same symbols, ordered word arguments and host responses"]) ++
    (if protectedCalls then ["Each reached word adapter saves control modes before its call and restores them on either status while retaining the provider's other effects"] else []) ++
    (if mode.strict then ["A failed control preflight preserves both the caller store and the host state"] else []) ++
    publicationFacts mode
  let assumptions := ["Arguments have their declared types and live positions",
      "Boolean inputs are zero or one. Integer inputs stored in words are sign- or zero-extended from their C storage width",
      "C object layout, helper macros, calling conventions, compilation and machine execution realize the modeled C operations"] ++
    (if ops.isEmpty then [] else ["For ordinary floating instructions between calls the listed primitives return the reference encodings"]) ++
    (if numeric.isEmpty then [] else ["The host supplies the numerical and library operations under the declared ambient policies"]) ++
    (if ext.isEmpty then [] else ["Each word provider initializes the outputs specified for its chosen return status"]) ++
    (if protectedCalls then ["Source responses include control restoration. The save and restore helpers preserve the provider's sticky flags"] else []) ++
    (if mode.strict then ["The control helper supplies the current thread's admission result"] else []) ++
    publicationPremises mode
  let fields := parameters mode ++ [("workers",encode w.members.length),("blocks",encode (w.members.map (·.pcs.length)).sum),
    ("providers",encode ext),("ambient",encode numeric),("primitives",encode ops),("forward",encode forward),("optimized",encode changed)]
  let fields := if let some steps := budget then ("budget",encode steps.val) :: fields else fields
  counted (proved names facts assumptions) fields

def optimizedMixed? (graph : Checked) (l : Native.Lowering) (name : String)
    (product : Result (RenderedFloating.Workers l)) : Option Value := do
  let cert ← (RenderedFloating.Hosted.compareWorker graph l name product).toOption
  return describeMixed cert.artifact.image .worker true

def mixedServices? (graph : Checked) (l : Native.Lowering) (name : String)
    (workers : Thunk (Result (RenderedFloating.Workers l))) : Option Value := do
  guard (hasServices graph)
  let direct ← (RenderedFloating.Hosted.inspect graph l name workers.get).toOption
  return describeMixed direct.image .worker

def mixedPublic? (graph : Checked) (name : String) (output : Thunk (Result C.Export))
    (candidate : Thunk (Result Checked)) : Option Value := do
  guard (hasServices graph)
  let public_ := output.get
  if let .ok c := RenderedFloating.Hosted.readPublic graph name public_ then
    return describeMixed c.call.image (.single c.call.adapter.strict)
  let unit ← public_.toOption
  let g ← candidate.get.toOption
  let c ← (RenderedFloating.Hosted.comparePublic graph g name (.ok unit)).toOption
  return describeMixed c.artifact.call.image (.single c.artifact.call.adapter.strict) true

def mixedTuple? (graph : Checked) (q : CheckedProc) (output : Thunk (Result C.Export))
    (candidate : Thunk (Result Native.Lowering)) : Option Value := do
  let c ← (RenderedFloating.Hosted.tupleProduct graph q.decl.name output.get candidate).toOption
  let h := c.call.header
  return describeMixed c.call.image (.tuple h.inputs h.width h.byValue h.strict) c.origin.changed

end Vive.Compiler.Coverage
