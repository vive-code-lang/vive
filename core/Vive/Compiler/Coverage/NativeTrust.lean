-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Foreign.Grants
import Vive.Core.Declarations.Projection

/-! The selected graph determines which implementations and host layouts
    remain trusted, independently of any lowering certificate. -/
namespace Vive.Compiler.Coverage
open Core
open JsonOutput (Value encode object)

private def nativeLeaf (q : CheckedProc) : Option Value := do
  let leaf ← q.decl.nativeLeaf
  let (kind,symbol) := match leaf with
    | .external s => ("external",some s) | .indirect s => ("indirect",some s)
    | .linked w => ("linked",some w.symbol) | .assembly _ => ("assembly",none)
    | .ambient _ => ("ambient",none) | .region .. => ("region",none)
  let obligations := match leaf with
    | .linked _ => [("grants",encode q.providerGrants)]
    | .region op =>
      let (address,extent) := op.fields
      [("addressField",encode address),("extentField",encode extent),("grants",encode q.providerGrants)]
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
      guard (r.isHostOwned || r.isHostView || r.allocator.isSome || r.disposer.isSome || !r.vtable.isEmpty)
      return object [("type",encode ty.spelling),("allocator",encode r.allocator),
        ("destructor",encode (r.disposer <|> r.hostBinding.map (·.dropSymbol))),("methods",encode (r.vtable.map Prod.fst))]
    | _ => none
  let dispatch := graph.procs.filterMap fun q =>
    if q.decl.isMethod || (graph.methods.lookup q.decl.name).isSome then some q.decl.name else none
  return object [("proved",encode false),
    ("trusted",encode ["lexical resolution and uncertified lowering","unverified optimizations and C rendering","C compiler and linker",
                       "runtime, host ABI and OS adapters","provider implementations and declared effects"]),
    ("leaves",encode (graph.procs.filterMap nativeLeaf)),("hostTypes",encode hosts),
    ("openDispatch",encode dispatch)]

end Vive.Compiler.Coverage
