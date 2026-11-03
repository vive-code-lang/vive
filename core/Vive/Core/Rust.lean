-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Rust.Function
import Vive.Core.ScalarInputs.Preservation

/-! Admit safe Rust exports and link the workers and tables used by each entry. -/
namespace Vive.Core.Rust

/-- Check the source profile and order callees before their callers, before
    constant folding or dead-edge removal can hide a source operation or cycle. -/
private def admission (graph : Checked) (entry : String) (entryTypes : List String) : Result (List (String × List String)) := do
  let mut pending := graph.procs
  let mut seen : Std.HashSet String := {}
  let mut order := #[]
  while !pending.isEmpty do
    let (ready,rest) := pending.partition fun q => q.code.all fun
      | .step (.call name ..) .. => seen.contains name
      | _ => true
    if ready.isEmpty then throw "borrowed Rust export needs acyclic procedure calls"
    for q in ready do
      if q.decl.foreignSymbol.isSome then throw "borrowed Rust export cannot call a foreign procedure"
      let types ← if q.decl.name == entry then pure entryTypes else argumentTypes q.decl
      for ins in q.code do
        match ins with
        | .fault => throw "borrowed Rust export cannot lower a faulting instruction"
        | .step (.call ..) .. | .jump _ | .ret _ => pure ()
        | .step op .. => discard <| primitive graph.records q.decl op
      seen := seen.insert q.decl.name
      order := order.push (q.decl.name,types)
    pending := rest
  return order.toList

private def emitUsing (program : Checked) (lower : String → Result Checked) (tables : PreparedTables)
    (name : String) : Result String := do
  let some root := program.findProc? name | throw s!"unknown procedure '{name}'"
  let outputs ← root.decl.hostEntryResults true
  if root.decl.foreignSymbol.isSome then throw "borrowed Rust export cannot call a foreign procedure"
  let entryTypes ← argumentTypes root.decl
  let header := "#[cfg(not(target_pointer_width = \"64\"))] compile_error!(\"requires 64-bit target\");"
  let concrete ← lower name
  let results ← EntryResults.make root.decl outputs
  let order ← admission concrete name entryTypes
  let optimized ← Optimizer.run concrete name
  let graph := optimized.graph
  let schema := HostView.schema graph.records (optimized.procedures.flatMap (·.proc.decl.slots.map (·.ty)))
  let generic := !schema.isEmpty
  let scannedTables := optimized.procedures.flatMap fun p => p.patterns.tableScans.toList.map (·.2.accessor)
  let plans := Std.HashMap.ofList (optimized.procedures.map fun w => (w.proc.decl.name,w))
  let mut workers : Workers := []
  let mut sections : List (Reference × Source) := []
  for (callee,types) in order do
    let some plan := plans[callee]? | continue
    let proc := plan.proc
    if proc.decl.name == name then
      sections := (.worker name,← definition schema concrete tables workers (.entry results) plan types) :: sections
    else
      let writebacks := proc.decl.args.zipIdx.filterMap fun (_,i) =>
        if ScalarInputs.retainsFormal graph proc i then none else some i
      let octets := if scannedTables.contains proc.decl.name && writebacks == [0] then
        (TableScans.accessor? proc).map fun t => (s!"VIVE_OCTETS_{workers.length}",t.table)
        else none
      if let some (symbol,table) := octets then
        sections := (.table symbol,⟨staticTable symbol table,[]⟩) :: sections
      let worker := { decl := proc.decl, symbol := s!"vive_worker_{workers.length}",
                      writebacks, octets := octets.map Prod.fst, generic : Worker }
      sections := (.worker proc.decl.name,← definition schema concrete tables workers (.worker worker) plan types) :: sections
      workers := worker :: workers
  -- Definitions were lowered callee first. In reverse order, each surviving
  -- caller marks exactly the workers and tables its emitted blocks refer to.
  let mut used := [Reference.worker name]
  let mut code := []
  for (ref,source) in sections do
    if used.contains ref then
      used := source.uses ++ used
      code := source.code :: code
  return String.intercalate "\n" (header :: (if generic then [HostView.Rust.trait schema] else []) ++ code)

def emit (program : Checked) (name : String) : Result String :=
  emitUsing program (lowerKeys program ·) .empty name

/-- Each source group checks its declarations once. Independently emitted
    roots can share the source's lazy, name-independent table results. -/
def prepare (p : Checked) (multipleEntries : Bool) : String → Result String :=
  let tables := PreparedTables.forExports p multipleEntries
  emitUsing p p.reachable tables

end Vive.Core.Rust
