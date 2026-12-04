-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Compiler.Optimization.Compaction.Emission
import Vive.Compiler.Rendered.Compaction.Product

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

/-- A complete worker can also satisfy the root's renderedWorker query. -/
def cursorWorkers (source : Checked) (l : Native.Lowering) (root : String) : Option Value × Option Value := Id.run do
  let src := Rendered.Compaction.sources source l.graph
  if src.isEmpty then return (none,none)
  let out ← match Rendered.Emitted.read l with
    | .ok out => pure out
    | .error why => return (none,some (unsupported source root none why))
  let rows := Rendered.Compaction.images source l src out
  let worker := (rows.find? (·.1 == root)).map (fun row => finishReport [row])
  if let some missing := src.find? fun s => !rows.any (·.1 == s.1) then
    return (worker,some (unsupported source missing.1 none "C worker is outside the compact finish profile"))
  return (worker,some (finishReport rows))

end Vive.Compiler.Coverage
