-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Exchange.Unit
import Vive.Compiler.Optimization.Filling
import Vive.Compiler.ProofReport.Claims

namespace Vive.Compiler.Coverage
open Core ProofReport Optimization.Exchange
open JsonOutput (Value encode object)

private def method : Move → String
  | .swap .. => "buffer.swap"
  | .reverse .. => "buffer.reverse_range"
  | .exchange .. => "exchange"
  | .member .. => "slots.exchange_field"

private def notices (l : Native.Lowering) :=
  l.workerFrames.flatMap fun f => (sites f.proc).map fun (pc,site) =>
    object [("procedure",encode f.proc.decl.name),("sourceName",encode f.proc.decl.sourceName),
      ("pc",encode pc),("operation",encode (method site.request.move)),("slot",encode site.request.store)]

def exchangeWorkers (l : Native.Lowering) (root : String) (product : Thunk (Result (Rendered.Emitted l))) : Option Value :=
  let rows := notices l
  if rows.isEmpty then none else
    match Optimization.Exchange.verify l root product.get with
    | .error why => some (unsupported l.graph why.procedure why.pc why.reason)
    | .ok _ =>
      let proof := proved
        ["Vive.Compiler.Optimization.Exchange.Verified.selected","ViveProofs.Renderer.Exchange.origin","ViveProofs.Renderer.Exchange.execution"]
        ["At each listed instruction in the selected graph the complete C statement, its enclosing function signature, label, slot operands, guard and both continuations match the plan in every service profile",
         "The moved leaves agree with both the logical element type and the emitted C layout. Every successful read is initialized. The result represents the exact Core residents and returned item, including self-swaps, sparse field projections and the half-open reversal interval",
         "Only the targeted leaves may change. Both outcomes preserve the Core memory ledger. Refusal preserves the complete Core frame and C heap"]
        ["At the statement label the C operands, descriptor lengths, occupancies and typed cells represent the Core values in distinct valid homes. The backing byte extents fit size_t and the word operands remain valid until their final use",
         "The C compiler implements the emitted declarations, pointer operations, word arithmetic and typed assignment. Sparse membership uses the checked vv_slots_has helper from the runtime header"]
      let counts := counted proof [("instructions",encode rows.length),("profiles",encode C.Service.Profile.all.length)]
      some (withField counts "instances" (encode rows))

def fillWorkers (l : Native.Lowering) (root : String) (product : Thunk (Result (Rendered.Emitted l))) : Option Value :=
  let rows := l.workerFrames.flatMap fun f => (Optimization.Filling.sites f.proc).map fun (pc,q) =>
    object [("procedure",encode f.proc.decl.name),("sourceName",encode f.proc.decl.sourceName),
      ("pc",encode pc),("operation",encode (if q.first.isSome then "buffer.fill" else "buffer.extend_to")),
      ("slot",encode q.dst),("seed",encode q.seed)]
  if rows.isEmpty then none else
    match Optimization.Filling.survey.verify l root product.get with
    | .error why => some (unsupported l.graph why.procedure why.pc why.reason)
    | .ok _ =>
      let proof := proved
        ["Vive.Compiler.Optimization.Filling.selected","ViveProofs.Renderer.Filling.origin","ViveProofs.Renderer.Filling.execution"]
        ["Each complete statement at the selected worker signature and label uses the Core operands, guard, seed, typed stores and both continuations in every service profile",
         "The resulting length and leaves represent the Core residents at every alignment. Only the length and destination leaves in the interval may change. Refusal preserves both frames, and neither outcome changes the memory ledger"]
        ["At entry the descriptors, operands, live residents and seed represent the Core values in distinct valid homes. The allocation and its byte extent fit size_t",
         "The C implementation realizes the declared types, address and size arithmetic, typed copies and memcpy"]
      let counts := counted proof [("instructions",encode rows.length),("profiles",encode C.Service.Profile.all.length)]
      some (withField counts "instances" (encode rows))

end Vive.Compiler.Coverage
