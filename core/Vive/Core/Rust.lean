-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Rust.Function
import Vive.Core.ScalarInputs.Preservation

/-! Admit safe Rust exports and link the workers and tables used by each entry. -/
namespace Vive.Core.Rust

/-- Check the source profile and order callees before their callers, before
    constant folding or dead-edge removal can hide a source operation or cycle. -/
private def admission (graph : Checked) (values : Values) (entry : String) (entryTypes : List String) : Result (List (String × List String)) := do
  let mut pending := graph.procs
  let mut seen : Std.HashSet String := {}
  let mut order := #[]
  while !pending.isEmpty do
    let (ready,rest) := pending.partition fun q => q.code.all fun
      | .step (.call name ..) .. => seen.contains name
      | _ => true
    if ready.isEmpty then throw "borrowed Rust export needs acyclic procedure calls"
    for q in ready do
      if q.decl.needsHost then throw "borrowed Rust export cannot call a foreign procedure"
      let types ← if q.decl.name == entry then pure entryTypes else argumentTypes q.decl values
      for ins in q.code do
        match ins with
        | .fault => throw "borrowed Rust export cannot lower a faulting instruction"
        | .step (.call ..) .. | .jump _ | .ret _ => pure ()
        | .step op .. => discard <| primitive graph.records q.decl values op
      seen := seen.insert q.decl.name
      order := order.push (q.decl.name,types)
    pending := rest
  return order.toList

private structure Definition where
  emitter : Emitter
  types : List String
  table : Option (String × WordTable)

private structure Module where
  concrete : Checked
  values : Values
  schema : List Record
  definitions : Array Definition

/-- Bind the admitted worker ABI before qualifying any loop exit. Inspection
    and emission consume the same prepared definitions in callee-first order. -/
private def planModule (program : Checked) (lower : String → Result Checked)
    (name : String) (goal : Loops.Goal) (policy : Loops.PolicyFile) : Result Module := do
  let root ← program.procedure name
  let outputs ← root.decl.hostEntryResults true
  if root.decl.needsHost then throw "borrowed Rust export cannot call a foreign procedure"
  let concrete := (← lower name).declineAssembly
  let values ← Values.ofProgram concrete
  let entryTypes ← argumentTypes root.decl values
  let results ← EntryResults.make root.decl outputs
  let order ← admission concrete values name entryTypes
  let optimized ← Optimizer.run concrete name (policy := policy)
  let graph := optimized.graph
  let schema := HostView.schema graph.records (optimized.procedures.flatMap (·.proc.decl.slots.map (·.ty)))
  let generic := !schema.isEmpty
  let scannedTables := Std.HashSet.ofList <| optimized.procedures.flatMap fun p =>
    p.loops.patterns.tableScans.toList.map (·.2.accessor)
  -- Specialization preserves the admitted signature and only removes calls or
  -- redirects them to an instance of the same callee. The source order also
  -- puts all instances of a callee before every caller that can reference it.
  let instances := optimized.procedures.foldl (fun (m : Std.HashMap String (List Optimizer.Procedure)) w =>
    let source := w.callContext.elim w.proc.decl.name (·.source)
    m.insert source (w :: m.getD source [])) {}
  let ordered := order.flatMap fun (source,types) =>
    (instances.getD source []).reverse.map (·,types)
  let mut workers : Workers := []
  let mut definitions := #[]
  for (plan,types) in ordered do
    let proc := plan.proc
    let callee := proc.decl.name
    let mut fn := Function.entry results
    let mut table := none
    if callee != name then
      let writebacks := proc.decl.args.zipIdx.filterMap fun (_,i) =>
        if ScalarInputs.retainsFormal graph proc i then none else some i
      let octets := if scannedTables.contains proc.decl.name then
        (Loops.Observed.accessor? proc writebacks).map fun t => (s!"VIVE_OCTETS_{workers.length}",t)
        else none
      table := octets
      let worker := { decl := proc.decl, symbol := s!"vive_worker_{workers.length}",
                      writebacks, octets := octets.map Prod.fst, generic : Worker }
      fn := .worker worker
    let outputs := Optimizer.FrameOutputs.mk fn.observed
    let validation := Loops.Observed.records outputs proc plan.loops.info
    let offers := Loops.Observed.recordOffers plan.loops.info validation .rust
    let selected := Loops.select plan.loops .rust goal offers fun offer => match offer.kind with
      | .tableScan => (plan.loops.patterns.tableScans[offer.entry]?).any fun scan =>
          workers.any fun w => w.decl.name == scan.accessor && w.octets.isSome
      | .ordered => (plan.loops.ordered[offer.index]?).any LoopOrdered.supports
      | _ => true
    let observed := Loops.Observed.reads proc plan.loops.patterns outputs selected validation
    let emitter : Emitter := ⟨schema,values,plan,workers,fn,observed,selected⟩
    definitions := definitions.push ⟨emitter,types,table⟩
    if let .worker worker := fn then workers := worker :: workers
  return ⟨concrete,values,schema,definitions⟩

private def emitUsing (program : Checked) (lower : String → Result Checked) (tables : PreparedTables)
    (goal : Loops.Goal) (policy : Loops.PolicyFile) (name : String) : Result String := do
  let prepared ← planModule program lower name goal policy
  let tableWords := tables.words prepared.concrete
  let mut sections : List (Reference × Source) := []
  for d in prepared.definitions do
    if let some (symbol,table) := d.table then
      sections := (.table symbol,⟨staticTable symbol table,[]⟩) :: sections
    sections := (.worker d.emitter.plan.proc.decl.name,← d.emitter.definition tableWords d.types) :: sections
  -- Definitions were lowered callee first. In reverse order, each surviving
  -- caller marks exactly the workers and tables its emitted blocks refer to.
  let mut used := [Reference.worker name]
  let mut code := []
  for (ref,source) in sections do
    if used.contains ref then
      used := source.uses ++ used
      code := source.code :: code
  let header := "#[cfg(not(target_pointer_width = \"64\"))] compile_error!(\"requires 64-bit target\");"
  let comparesText := prepared.concrete.procs.any fun p => p.code.any fun
    | .step (.host (.textEq ..)) .. => true
    | _ => false
  return String.intercalate "\n" (header :: prepared.values.declarations ++ (if prepared.schema.isEmpty then [] else [HostView.Rust.trait prepared.schema comparesText]) ++ code)

def emit (program : Checked) (name : String) : Result String :=
  emitUsing program (lowerKeys program ·) .empty .speed {} name

/-- Inspect the same admitted concrete workers and ABI-qualified choices
    used by the safe Rust exporter before unused symbols are pruned. -/
def plansFor (p : Checked) (root : String) (goal := Loops.Goal.speed) (concrete : Option Checked := none)
    (policy : Loops.PolicyFile := {}) :
    Result (List (Optimizer.Procedure × Loops.Selection)) := do
  let lower := concrete.elim p.reachable (fun graph _ => pure graph)
  let prepared ← planModule p lower root goal policy
  return prepared.definitions.toList.map fun d => (d.emitter.plan, d.emitter.selected)

/-- Each source group checks its declarations once. Independently emitted
    roots can share the source's lazy, name-independent table results. -/
def prepareWithGoal (p : Checked) (multipleEntries : Bool) (goal : Loops.Goal) (policy : Loops.PolicyFile := {}) : String → Result String :=
  let tables := PreparedTables.forExports p multipleEntries
  emitUsing p p.reachable tables goal policy

def prepare (p : Checked) (multipleEntries : Bool) : String → Result String :=
  prepareWithGoal p multipleEntries .speed

end Vive.Core.Rust
