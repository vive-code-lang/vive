-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport.Claims
import Vive.Core.Native.MappedC.Bodies.Disposal
import Vive.Core.Native.MappedC.Bodies.Faults
import Vive.Compiler.Rendered.Aggregates.Public
import Vive.Compiler.Rendered.Aggregates.Staged
import Vive.Compiler.Rendered.Aggregates.Incoming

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

private def disposal? (src : Checked) (name sym : String) (u : C.TranslationUnit) : Option Value := do
  let c ← Native.MappedC.Bodies.inspectDisposal src name sym u
  let refs := ["source","request","worker","running"].map ("ViveProofs.ABI.Aggregates.Disposal." ++ ·)
  let report := proved refs
    ["The worker invokes the declared disposer exactly once with its ordered word fields and returns the original procedure's status",
     "Reference consumes the receiver and preserves its heap. C finishes in the state returned by the host hook",
     "A shorter instruction budget leaves C running and exhausts Reference fuel"]
    ["A live product with the declared word fields, initialized C storage and the declared C layout",
     "C obeys the modeled preprocessing and linkage. The void host hook returns normally and its effects are external to the Reference heap"]
  return counted (withField report "disposer" (encode c.hook)) [("workers",encode 1),("inputWords",encode c.width)]

def renderedAggregate? (src : Checked) (l : Native.Lowering) (name : String)
    (raw : Thunk (Result (Rendered.Emitted l))) (symbols : Thunk (List String)) : Option Value := do
  guard (l.workerFrames.any (fun f => f.proc.decl.slots.any (fun s => s.ty matches .named ..)))
  let u ← raw.get.toOption
  guard (!(C.Mapped.Body.products u.unit.declarations).entries.isEmpty)
  if l.faulty.contains name then
    if let .ok image := Native.MappedC.Bodies.Faults.inspect src name (l.toModule.symbol name) u.unit then
      let refs := ["ViveProofs.ABI.Mapped.Bodies.Faults.agreement",
        "Vive.C.Mapped.Body.Parser.inert_helpers","Vive.C.Resources.body_issued"]
      let body := proved refs
        ["The original graph and the complete C worker group agree on success, ordinary refusal and arithmetic faults",
         "Each finite run avoids undefined modeled operations. Live results agree on ordinary exits",
         "A fault takes the negative status through every suspended caller. The typed frames and linked C cleanup leave the heap unchanged"]
        ["Typed inputs and initialized C cells representing each live argument",
         "Private, distinct storage for restricted parameters and sufficient call stack",
         "The C implementation obeys the modeled integer operations, preprocessing and linkage"]
      return counted (withField body "comparison" (encode "direct")) (details u.unit image.group.keys)
  let .ok cert := Rendered.Aggregates.verify src l name (.ok u) | disposal? src name (l.toModule.symbol name) u.unit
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

/-- Check a public call into a group with automatic aggregate storage. -/
def aggregateExport? (src : Checked) (q : CheckedProc) (lowering : Thunk (Result Native.Lowering))
    (external : Thunk (Result C.Export)) : Option Value := do
  let k := q.decl.args.countP (!·.live)
  let ordinary := q.decl.args.all fun v => v.ty == .word || k != 1 && Native.MappedC.logical v.ty == some .word
  guard (ordinary || k == 1 && q.decl.args.all fun v => match Native.MappedC.logical v.ty with
    | some .word | some .flag | some .octet | some (.fixed _) | some (.product _) => true
    | _ => false)
  guard (src.procs.any (fun p => p.decl.slots.any (fun s => s.ty matches .named ..)))
  let u ← external.get.toOption
  guard (!(C.Mapped.Body.products u.unit.declarations).entries.isEmpty)
  let l ← lowering.get.toOption
  let n := q.decl.args.length-k
  if !ordinary then
    let (base,call,extra,test,claims,assumptions,keys) ← if q.decl.args.any (fun v => v.live && (v.ty matches .named ..)) then do
      let ⟨mode,c⟩ ← (Rendered.Aggregates.Incoming.read src l.graph q.decl.name u (Optimization.choices l)).toOption
      pure ("Incoming","incoming",["preflight","ranges","decision"],mode,
        ["The adapter checks input alignment, byte ranges, separation from the destination, readiness and the declared bounds on active members"],
        ["Typed arguments, matching initialized snapshot members and ready bytes on paths that read them, and the declared native sizes and alignments"],
        c.worker.keys)
    else do
      let ⟨mode,c⟩ ← (Rendered.Aggregates.Staged.read src l.graph q.decl.name u (Optimization.choices l)).toOption
      pure ("Staged","staged",[],mode,["Out-of-domain inputs refuse before entering the worker"],
        ["Inputs in the declared integer and boolean carriers"],c.worker.keys)
    let qualify := fun name => "ViveProofs.ABI.Aggregates." ++ base ++ "." ++ name
    let (execution,refs,host) := match test with
      | C.Scalar.StatusTest.one =>
        ("For admitted arguments every instruction budget agrees with the selected original graph. A fault or a false return refuses the public call. Only status one publishes the result. The worker makes no provider calls",
         ["ViveProofs.ABI.Aggregates.Signed.selected","ViveProofs.ABI.Aggregates.Signed." ++ call],[])
      | .nonzero =>
        ("For admitted arguments the original graph and the public call agree on completed statuses, the live result and the final provider state",
         ["source","source_to_c","c_to_source","defined"].map qualify,
         ["Synchronous providers initialize their promised output stages and return without escaping pointers"])
    let report := proved (refs ++ ("rejected" :: extra).map qualify)
      (["The public adapter and its complete worker group are read from the same C unit, including guarded aggregate declarations",
        execution ++ ". The Reference heap is preserved",
        "Success commits one scalar or one ready snapshot. Refusal preserves the destination. Preflight refusal does not enter the worker",
        "Each finite C execution avoids undefined modeled reads and operations"] ++ claims)
      (assumptions ++ host ++ ["A writable destination of the declared C type",
        "Sufficient call stack and a C toolchain implementing the modeled integer and range operations, preprocessing and calling conventions"])
    return counted report (details u.unit keys ++ [("inputs",encode n),("providers",encode u.providers.length)])
  let c ← (Rendered.Aggregates.Public.read src l.graph q.decl.name n k false (.ok u) (Optimization.choices l)).toOption
  let refs := ["source","correspondence","defined","admission","rejected","unrestricted","ranges"]
  let refs := if k == 0 then refs ++ ["status_iff"] else refs
  let report := proved (refs.map ("ViveProofs.ABI.Aggregates.Public." ++ ·))
    ["The public word adapter and its complete worker group with private aggregate storage parse from the same emitted C unit",
     "An admitted public call and the original graph have the same terminating statuses, result words and final provider state. The source heap is preserved",
     "Success publishes every result. Refusal preserves the caller store. The declared integer bounds and range checks decide admission before any host call",
     "Each finite C execution avoids undefined modeled reads and operations"]
    ["Word inputs of the declared arity and writable result cells where the wrapper requires them",
     "Synchronous host services initialize the promised stages for each exit and return without escaping pointers",
     "Sufficient call stack and a C toolchain implementing the modeled integer operations, range helpers, macros and calling conventions"]
  return counted report (details u.unit c.worker.image.keys ++
    [("inputWords",encode n),("resultWords",encode k),("providers",encode u.providers.length)])

end Vive.Compiler.Coverage
