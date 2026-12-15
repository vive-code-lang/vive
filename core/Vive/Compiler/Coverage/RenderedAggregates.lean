-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport.Claims
import Vive.Compiler.Rendered.Aggregates.Public

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

/-- Count only the structs and worker bodies in the selected group. -/
private def details (u : C.TranslationUnit) (keys : List Native.MappedC.Bodies.Key) :=
  let types := C.Mapped.Body.products u.declarations
  let funcs := C.Mapped.Body.parseUnit u.definitions types
  let used := (keys.map Prod.snd).eraseDups.filterMap (C.Mapped.Body.find funcs)
  let blocks := used.flatMap (·.blocks)
  let transfers := blocks.filter (fun (_,b) => b matches .product .. | .inject .. | .extract ..)
  let records := (used.flatMap (·.vars)).filterMap fun v => match v.ty with
    | .product name _ => some name
    | _ => none
  [("workers",encode used.length),("blocks",encode blocks.length),("products",encode records.eraseDups.length),
   ("transfers",encode transfers.length)]

def renderedAggregate? (src : Checked) (l : Native.Lowering) (name : String)
    (raw : Thunk (Result (Rendered.Emitted l))) (symbols : Thunk (List String)) : Option Value := do
  guard (l.workerFrames.any (fun f => f.proc.decl.slots.any (fun s => s.ty matches .named ..)))
  let u ← raw.get.toOption
  guard (!(C.Mapped.Body.products u.unit.declarations).entries.isEmpty)
  let cert ← (Rendered.Aggregates.verify src l name (.ok u)).toOption
  let base := "ViveProofs.ABI.Aggregates.Providers."
  let thms := ["source_to_c","c_to_source","safe","status_iff"].map (base ++ ·)
  let symbols := symbols.get
  let provider := if symbols.isEmpty then [] else
    ["The synchronous word service initializes the output stages required on its chosen exit and returns without unwinding",
     "The host implements the declared provider functions and their calling convention"]
  let body := proved thms
    ["The worker group, its automatic struct members and any variant discriminants are read from the emitted C unit",
     "The original graph and C group have the same completed statuses and corresponding live results, including fields of returned resources",
     "The same service response determines each external call. The final host states agree and the Reference heap is preserved",
     "Each finite C execution avoids undefined modeled reads and operations"]
    (["Typed inputs and initialized C cells representing each live argument, including all members of supplied resources",
      "Private, distinct storage for restricted parameters, and sufficient call stack",
      "The C implementation obeys the modeled integer operations, runtime helpers, preprocessing and linkage"] ++ provider)
  let body := withField body "comparison" (encode (if cert.2.isDirect then "direct" else "optimized"))
  let body := if symbols.isEmpty then body else withField body "providerSymbols" (encode symbols)
  return counted body (details u.unit cert.2.image.keys)

/-- A public word signature may drive a group whose private workers
    hold named field collections and stage synchronous host calls. -/
def aggregateExport? (src : Checked) (q : CheckedProc) (lowering : Thunk (Result Native.Lowering))
    (external : Thunk (Result C.Export)) : Option Value := do
  guard (q.decl.args.all (·.ty == .word))
  guard (src.procs.any (fun p => p.decl.slots.any (fun s => s.ty matches .named ..)))
  let u ← external.get.toOption
  guard (!(C.Mapped.Body.products u.unit.declarations).entries.isEmpty)
  let l ← lowering.get.toOption
  let k := q.decl.args.countP (!·.live)
  let n := q.decl.args.length-k
  let c ← (Rendered.Aggregates.Public.read src l.graph q.decl.name n k false (.ok u) (Optimization.choices l)).toOption
  let refs := ["source","correspondence","defined","invalid_destination","ranges"]
  let refs := if k == 0 then refs ++ ["status_iff"] else refs
  let report := proved (refs.map ("ViveProofs.ABI.Aggregates.Public." ++ ·))
    ["The public word adapter and its complete worker group with private aggregate storage parse from the same emitted C unit",
     "The public call and the original graph have the same terminating statuses, result words and final provider state. The source heap is preserved",
     "Success publishes every result. Refusal preserves the caller store. Failed range checks refuse before any host call",
     "Each finite C execution avoids undefined modeled reads and operations"]
    ["Word inputs of the declared arity and writable result cells where the wrapper requires them",
     "Synchronous host services initialize the promised stages for each exit and return without escaping pointers",
     "Sufficient call stack and a C toolchain implementing the modeled integer operations, range helpers, macros and calling conventions"]
  return counted report (details u.unit c.worker.image.keys ++
    [("inputWords",encode n),("resultWords",encode k),("providers",encode u.providers.length)])

end Vive.Compiler.Coverage
