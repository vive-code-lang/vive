-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport.Claims
import Vive.Compiler.Optimization.Compaction.Emission
import Vive.Compiler.Rendered.Compaction.Drain.Ordered

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode object)

def cursorInstructions (l : Native.Lowering) : Option Value :=
  match Optimization.Compaction.verify l with
  | .error issue => some (unsupported l.graph issue.worker issue.pc "cursor statement does not match its planned transfer")
  | .ok 0 => none
  | .ok n =>
    let report := proved
      ["ViveProofs.Renderer.Compaction.census","ViveProofs.Renderer.Compaction.statement","ViveProofs.Renderer.Compaction.Parsed.step"]
      ["Each ordinary compaction statement parses with the planned slot expressions, element type, transfer and labels in every worker variant",
       "At a reachable instruction the C transfer agrees with the Reference step on refusal, moved elements and live regions. Every success retains the backing identity. An omitted guard holds along the execution history of the selected graph",
       "Element addresses and index updates fit the backing and size_t. Gap and spare cells can contain arbitrary data"]
      ["The root has its declared arity. The native operands represent the live Reference values in valid, disjoint typed homes",
       "The allocation has the stated capacity and positive element size, with a byte extent representable in size_t. The C compiler implements its typed assignment, address projection or memcpy"]
    some (counted report [("instructions",encode n)])

private def finishFacts (row : Σ name, Rendered.Compaction.Image g l name) :=
  let c := row.2
  object [("procedure",encode row.1),("sourceName",encode c.input.proc.decl.sourceName),
    ("symbol",encode c.definition.worker.name),("element",encode c.input.elem.spelling)]

private def finishReport (rows : List (Σ name, Rendered.Compaction.Image g l name)) : Value :=
  let names := ["origin","contract","completed_iff","output_cells"]
  let result := proved (names.map ("ViveProofs.Renderer.Compaction.Finish." ++ ·))
    ["Each named source finish loop and its complete parsed C worker have the same exact completion threshold. A contiguous cursor takes two blocks. With a gap and n unread elements it takes 2*n+4",
     "The result owns the kept prefix followed by the unread suffix in the same backing allocation and capacity. Its physical cells are copied from the original suffix, even when the destination overlaps it. Cells outside the destination retain their original contents",
     "Reference returns success with the cursor and local vacant and with the input memory. The C worker writes the exact buffer through the result pointer"]
    ["The typed cursor describes matching live elements in a backing allocation with a representable byte extent. Parameter and local objects are valid and disjoint, and the old cursor descriptor is consumed",
     "The C compiler implements the declared types, parameter pointers, assignments and byte copies. A block budget counts labeled C blocks or Reference instructions"]
  withField (counted result [("workers",encode rows.length),("blocks",encode (rows.length*5))]) "instances" (encode (rows.map finishFacts))

private def intoFacts (row : Σ name,Rendered.Compaction.Into.Image g l name) :=
  let c := row.2
  object [("procedure",encode row.1),("sourceName",encode c.input.proc.decl.sourceName),
    ("symbol",encode c.worker.name),("element",encode c.input.types.element.spelling),("operation",encode c.input.kind.name)]

private def intoReport (rows : List (Σ name, Rendered.Compaction.Into.Image g l name)) : Value :=
  let names := ["origin","begin_","take","exhausted","length","slice","remaining","release","helpers"]
  let result := proved (names.map ("ViveProofs.Renderer.Compaction.Into." ++ ·))
    ["The admitted cursor wrapper, element type, emitted C declarations and every block match the listed operation",
     "The consuming endpoints return the same element and residual cursor at either end. Exhaustion preserves the result pointer. The length and borrowed view describe exactly the contiguous unread suffix. A zero-length view has a null data pointer",
     "Recovery invokes the finish worker in the same translation unit and returns the live contents in their original allocation and capacity. Empty release calls the allocator once with the original backing. An earlier release retains the entire iterator",
     "Each operation has an exact C block count including the nested finish loop, sufficient for the corresponding Reference return"]
    ["The input belongs to the operation's typed model. Empty release takes a consuming iterator with no kept prefix. All typed homes are valid and disjoint, and the live region fits its backing and size_t",
     "The runtime satisfies the separately checked header model. The C compiler implements the declared types, parameter pointers, assignments and byte copies. The allocator honors the free call"]
  let n := rows.foldl (fun k row => k + row.2.worker.blocks.length) 0
  withField (counted result [("workers",encode rows.length),("blocks",encode n)]) "instances" (encode (rows.map intoFacts))

private def domainName : Rendered.Compaction.Drain.Domain → String
  | .ordered => "ordered endpoints"
  | .unused => "unreachable"

private def drainFacts (row : Σ name, Rendered.Compaction.Drain.Case g l root name) :=
  let info := fun (ordered : Bool) (c : Rendered.Compaction.Drain.Image g l row.1 ordered) =>
    [("procedure",encode row.1),("sourceName",encode c.input.proc.decl.sourceName),
      ("symbol",encode c.worker.name),("element",encode c.input.types.element.spelling)]
  match row.2 with
  | .ordinary c => object (info false c)
  | .ordered c =>
    object (info true c.image ++ [("sourceEntry",encode (domainName c.initial)),("selectedEntry",encode (domainName c.final_))])

private def blockCount : Rendered.Compaction.Drain.Case g l root name → Nat
  | .ordinary c => c.worker.blocks.length
  | .ordered c => c.image.worker.blocks.length

private def drainReport (rows : List (Σ name, Rendered.Compaction.Drain.Case g l root name)) : Value :=
  let names := ["reverse","specializedReverse","rotate","begin_","take","length","slice","finish","close","settled","discard","discarded"]
  let result := proved ("Vive.Compiler.Rendered.Compaction.Drain.Image.origin" ::
      names.map ("ViveProofs.Renderer.Compaction.Drain." ++ ·))
    ["If the private reversal omits its endpoint comparison, each listed entry fact is derived on all call paths from the selected root in the corresponding graph. The specialized guarantee applies to such invocations",
     "The listed source workers match their parsed C bodies, including the complete nested call chains, typed swap leaves, record wrappers and projections",
     "Reversal and rotation preserve the backing and the physical cells outside the selected range. Opening a drain retains the prefix and suffix in order and positions the cursor at the selected sequence. Invalid bounds preserve the vector",
     "The endpoints, count and view describe the unread interval. The empty finish recovers the surviving residents and capacity. Early close releases unread residents from the front. Discard then drops the surviving vector. Both match Core release effects",
     "Each exact C label count including nested workers suffices for the corresponding Core return"]
    ["The input satisfies the specified typed model. Its backing is live, its byte extent fits size_t, and the homes of the parameters and locals are valid and disjoint",
     "The C compiler implements the declared types, field assignments and runtime calls. Destruction uses the checked runtime header, represented payloads, a paired prior ledger and an allocator honoring frees"]
  let n := rows.foldl (fun k row => k + blockCount row.2) 0
  withField (counted result [("workers",encode rows.length),("blocks",encode n)]) "instances" (encode (rows.map drainFacts))

private def group {α : String → Type} (source : Checked) (root : String) (expected : List String)
    (rows : List (Σ n,α n)) (report : List (Σ n,α n) → Value) (message : String) :
    Option Value × Option Value := Id.run do
  if expected.isEmpty then return (none,none)
  let worker := (rows.find? (·.1 == root)).map (fun row => report [row])
  if let some missing := expected.find? fun n => !rows.any (·.1 == n) then
    return (worker,some (unsupported source missing none message))
  return (worker,some (report rows))

structure CursorReports where
  worker : Option Value := none
  finish : Option Value := none
  consuming : Option Value := none
  drain : Option Value := none

/-- Read the emitted product and its C definitions once for the cursor families. -/
def cursorWorkers (source : Checked) (l : Native.Lowering) (root : String)
    (product := Thunk.mk fun _ => Rendered.Emitted.read l) : CursorReports := Id.run do
  let src := Rendered.Compaction.sources source l.graph
  let range := Rendered.Compaction.Drain.targets l.graph
  let iter := Rendered.Compaction.Into.sources source l.graph range
  if src.isEmpty && iter.isEmpty && range.isEmpty then return {}
  let out ← match product.get with
    | .ok out => pure out
    | .error why =>
      let err := unsupported source root none why
      return ⟨none,src.head?.map (fun _ => err),iter.head?.map (fun _ => err),range.head?.map (fun _ => err)⟩
  let index := C.Scalar.DefinitionIndex.prepare C.Compaction.worker out.unit.definitions
  let (a,finish) := group source root (src.map Sigma.fst) (Rendered.Compaction.readAll src index)
    finishReport "C worker is outside the compact finish profile"
  let (b,consuming) := group source root (iter.map Sigma.fst) (Rendered.Compaction.Into.images index iter)
    intoReport "C worker is outside the consuming vector profile"
  let (c,drain) := group source root range (Rendered.Compaction.Drain.casesFor index source root range)
    drainReport "source or C worker is outside the vector drain profile"
  return ⟨a <|> b <|> c,finish,consuming,drain⟩

end Vive.Compiler.Coverage
