-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Core.Native.Transfers.Check
import Vive.Core.Native.Bounds

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode object)

private def nativeLeaf (q : CheckedProc) : Option Value := do
  let leaf ← q.decl.nativeLeaf
  let (kind,symbol) := match leaf with
    | .external s => ("external",some s) | .indirect s => ("indirect",some s)
    | .linked w => ("linked",some w.symbol) | .assembly _ => ("assembly",none)
    | .ambient _ => ("ambient",none)
  let obligations := match leaf with
    | .linked w => [("grants",encode w.grants)]
    | .external _ | .indirect _ =>
      [("threadSafe",encode q.decl.threadSafeForeign),("noescape",encode q.decl.foreignMode.borrowsBytes)]
    | _ => []
  return object <| [("procedure",encode q.decl.name),("sourceName",encode q.decl.sourceName),
    ("location",encode q.decl.location),("kind",encode kind),("symbol",encode symbol),
    ("callback",encode (q.decl.callback.map Prod.fst))] ++ obligations

def nativeTrust (graph : Checked) : Result Value := do
  let records := Std.HashMap.ofList (graph.records.map fun r => (r.name,r))
  let types ← Ty.storedTypes records (graph.procs.flatMap fun q => q.decl.slots.map (·.ty))
  let hosts := types.filterMap fun ty => match ty with
    | .host _ => some (object [("type",encode ty.spelling)])
    | .named name _ => do
      let r ← records[name]?
      guard (r.isHostOwned || r.isHostView || r.allocator.isSome || !r.vtable.isEmpty)
      return object [("type",encode ty.spelling),("allocator",encode r.allocator),
        ("destructor",encode (r.hostBinding.map (·.dropSymbol))),("methods",encode (r.vtable.map Prod.fst))]
    | _ => none
  let dispatch := graph.procs.filterMap fun q =>
    if q.decl.isMethod || (graph.methods.lookup q.decl.name).isSome then some q.decl.name else none
  return object [("proved",encode false),
    ("trusted",encode ["lexical resolution and uncertified lowering","unverified optimizations and C rendering","C compiler and linker",
                       "runtime, host ABI and OS adapters","provider implementations and declared effects"]),
    ("leaves",encode (graph.procs.filterMap nativeLeaf)),("hostTypes",encode hosts),
    ("openDispatch",encode dispatch)]

/-- One default source export. Independent object files carry their own
    input plans and need to be inspected at their own lowering boundary. -/
private def transfers (l : Native.Lowering) (root : String) : Value :=
  match Native.Transfers.inspect l with
  | .error why => unsupported l.graph root none why
  | .ok checked =>
    let external_ := checked.retention.claims.filter fun (n,_) =>
      (l.graph.findProc? n).any (·.decl.nativeLeaf.isSome)
    let body := (if external_.isEmpty then proved else conditional)
      ["Vive.Core.Native.Transfers.preparedInputs","Vive.Core.Native.Transfers.Certificate.selected",
       "Vive.Core.Native.Transfers.Certificate.joined","Vive.Core.Native.Transfers.Call.emitted",
       "Vive.Core.Native.Transfers.Call.prototype","Vive.Core.Native.Transfers.Call.published",
       "Vive.Core.Native.Transfers.Call.entered","Vive.Core.Native.Transfers.Call.refused",
       "Vive.Core.Native.Transfers.Call.popped","Vive.Core.Native.Transfers.Call.external",
       "Vive.Core.Native.Transfers.Live.moved","Vive.Core.Native.Transfers.Live.vacated",
       "Vive.Core.Native.Transfers.Live.dropped","Vive.Core.Native.Transfers.faultLabel","Vive.Core.Native.Transfers.faultOwners"]
      ["The native and Reference call operands agree, including overlapping read-only inputs, window preflight and nested refusal",
       "Selected worker declarations agree with the call plan. Symbolic moves, drops and fault labels account for the remaining live slots"]
      ["Default whole-graph lowering with admitted byte loans and valid window inputs",
       "Distinct writable addresses, recorded frame masks and provider retention of the declared inputs",
       "C data layout, rendering, host bindings, destructor execution and machine code remain trusted"]
    counted body [("retained",encode checked.retention.claims.length),("opaque",encode external_.length)]

private def providerFacts (contract : Native.Bounds.ProviderContract) : Value :=
  let row := fun (facts : ReturnBounds.Row) => facts.map fun f =>
    object [("view",encode f.view),("index",encode f.index),("width",encode f.width)]
  object [("procedure",encode contract.name),("symbol",encode contract.symbol),
    ("retained",encode contract.retained),("ok",encode (row contract.success)),("err",encode (row contract.refusal))]

private def bounds (l : Native.Lowering) (root : String) : Value :=
  let report := Native.Bounds.inspect l
  let extra := report.providers.filter (!·.byValue)
  let facts := [
    "Each omitted check authorized by a worker table fits the live descriptor at the actual access",
    "Specialized bodies require their dispatch gate. A changed address or absent evidence keeps the check"]
  let inputs := ["Default source export, a reached instruction with the recorded descriptor, a valid index value and root arity",
    "For a specialized worker, the matching range or full-store gate holds"]
  let result :=
    if report.sourceTables then proved
      ["Vive.Core.Native.Bounds.inspected_bound","Vive.Core.Native.Bounds.prepared",
       "Vive.Core.Native.GuardedAccess.selected"] facts inputs
    else if report.providerTables then conditional
      ["Vive.Core.Native.Bounds.provider_frame","Vive.Core.Native.Bounds.provider_prefix",
       "Vive.Core.Native.Bounds.abi_supply","Vive.Core.Native.GuardedAccess.selected"]
      facts (inputs ++ ["Providers honor the staged input contract. Additional outcome-specific obligations are listed in providerFacts"])
    else unsupported l.graph root none "call arity or shared input retention is unproved"
  let result := counted result [("ordinary",encode report.ordinary),("guarded",encode report.guarded),
    ("full",encode report.full),("checked",encode report.checked),("byOrigin",encode report.producers)]
  match result with
  | .object entries => object (("providerFacts",encode (extra.map providerFacts)) :: entries)
  | _ => result

def nativeReports (graph : Checked) (root : String) (concrete : Bool) : List (String × Value) :=
  if !concrete then [] else
    match Native.Lowering.prepare graph root "" false (admittedByteLoans := true) with
    | .error why =>
      let gap := unsupported graph root none why
      [("nativeTransfers",gap),("nativeBounds",gap)]
    | .ok l => [("nativeTransfers",transfers l root),("nativeBounds",bounds l root)]

end Vive.Compiler.Coverage
