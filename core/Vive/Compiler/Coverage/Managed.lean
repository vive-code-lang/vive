-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Compiler.Rendered.Owners

/-! Read public word exports with private native storage. A
successful reader retains both the original source comparison
and the actual public wrapper and worker. -/
namespace Vive.Compiler.Coverage

open Core ProofReport
open JsonOutput (Value encode)
open ValueABI.Rendered (Schema)

def managed? (schema : Schema) (graph : Checked) (name : String) (plan : Rendered.Candidate)
    (external : Thunk (Result C.Export)) : Option Value := do
  let q ← graph.findProc? name
  guard (q.decl.slots.any fun s => s.ty == .owner)
  let im ← (Rendered.Owners.read schema graph name false external.get plan).toOption
  let base := "ViveProofs.ABI.Mapped.Owners.Words."
  let theorems := ["definitions","linked_refusal","correspondence","source_to_c","c_to_source","linked_iff"].map (base ++ ·)
  let (receipts,once) := if (Reference.FrameOccupancy.Composition.certify (Inspect.declarations im.selected.target) im.selected.target name).isOk then
    ([base ++ "released_once"],["Each issued identity occurs exactly once in the release stream"])
    else ([],[])
  let body := proved (theorems ++ receipts) (once ++
    ["The result-pointer checks precede entry to the managed worker. Refusal retains all caller objects",
     "The public word wrapper and its private worker parse from the issued C unit. The runtime header supplies allocation, drop, arithmetic and guard helpers",
     "The original selected graph and the C function have the same finite replies, including the ordered result words, allocation attempts, issued identities and release order",
     "Every reached load is initialized and in bounds. A completed call holds zero words and balances created and released owner counts"])
    ["Ordered public word inputs, valid writable result objects, a fresh invocation ledger and enough storage for worker frames",
     "The supplied header is accepted by Mapped.Owners.runtime? and the Reference policy agrees with reached allocation decisions, including size refusals before the hook",
     "The allocation-result hook preserves pointer identity. Allocations supply fresh storage, calloc initializes it, and free consumes the supplied pointer",
     "The C toolchain obeys the modeled uint64_t operations, 64-bit pointers and size_t, macros, helpers and calling convention"]
  let body := withField body "comparison" (encode (if im.selected.path.isDirect then "direct" else "optimized"))
  let worker := im.selected.body.cert.root.worker
  let sites := im.selected.body.cert.table.filter fun (pc,_) => worker.fetch (C.label pc) matches some (.owner ..)
  guard !sites.isEmpty
  return counted body [("workers",encode 1),("blocks",encode worker.blocks.length),("inputWords",encode schema.arity),
    ("resultWords",encode schema.width),("destinationChecks",encode im.public_.adapter.ranges.length),("ownerSites",encode sites.length)]

end Vive.Compiler.Coverage
