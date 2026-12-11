-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport.Claims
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
  guard (graph.procs.any (fun q => q.decl.slots.any fun s => s.ty == .owner || s.ty == .buf .word))
  let im ← (Rendered.Owners.read schema graph name false external.get plan).toOption
  let workers := im.selected.body.cert.workers
  let blocks := workers.flatMap (·.worker.blocks)
  let sites := blocks.countP (fun (_,b) => b matches .owner ..)
  let vectors := blocks.countP (fun (_,b) => b matches .owner (.vector ..))
  guard (sites > 0)
  let base := "ViveProofs.ABI.Mapped.Owners.Words."
  let theorems := ["definitions","workers","linked_refusal","correspondence","source_to_c","c_to_source","linked_iff"].map (base ++ ·)
  let (receipts,once) := if im.selected.body.cert.receipts?.isSome then
    ([base ++ "released_once"],["Each issued word-owner identity occurs exactly once in the release stream"])
    else ([],[])
  let (linked,transfers) := if vectors > 0 then
    (["ViveProofs.ABI.Mapped.Vectors.linked_drop"],["Each named word-vector destructor resolves in the issued unit and releases its original reservation pointer"]) else ([],[])
  let allocator := if vectors > 0 then
    ["A successful realloc supplies the requested bytes and preserves the live prefix. A refused request retains its old allocation"] else []
  let body := proved (theorems ++ receipts ++ linked) (once ++ transfers ++
    ["The result-pointer checks precede entry to the managed worker. Refusal retains all caller objects",
     "The public word wrapper and its selected workers parse from the issued C unit. The runtime header supplies allocation, drop, arithmetic and guard helpers",
     "The original selected graph and the C function have the same finite replies, including the ordered result words, allocation attempts, issued identities and release order",
     "Every reached load is initialized and in bounds. A completed call holds zero words and balances created and released owner counts"])
    (allocator ++ ["Ordered public word inputs, valid writable result objects, a fresh invocation ledger and enough storage for worker frames",
     "The supplied header is accepted by Mapped.Owners.runtime? and the Reference policy agrees with reached allocation decisions, including size refusals before the hook",
     "The allocation-result hook preserves pointer identity. Allocations supply fresh storage, calloc initializes it, and free consumes the supplied pointer",
     "The C toolchain obeys the modeled uint64_t operations, 8-bit bytes, 64-bit pointers and size_t, macros, helpers and calling convention"])
  let body := withField body "comparison" (encode (if im.selected.path.isDirect then "direct" else "optimized"))
  let vectorSites := if vectors > 0 then [("vectorSites",encode vectors)] else []
  return counted body (vectorSites ++ [("workers",encode workers.length),("blocks",encode blocks.length),("inputWords",encode schema.arity),
    ("resultWords",encode schema.width),("destinationChecks",encode im.public_.adapter.ranges.length),("ownerSites",encode (sites-vectors))])

end Vive.Compiler.Coverage
