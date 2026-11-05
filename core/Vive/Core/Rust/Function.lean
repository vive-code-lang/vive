-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Rust.Blocks
import Vive.Core.Rust.Records
import Vive.Core.Rust.StridePairs
import Vive.Core.Tabulate
import Vive.Core.Optimize.LoadRunPlan
import Vive.Core.Rust.LoopOrdered
import Vive.Core.Rust.LoopLanes
import Vive.Core.Rust.LoopAffine

/-! Lower one admitted Rust procedure using the shared optimizer plan. -/
namespace Vive.Core.Rust

/-- Place a guarded schedule immediately before its scalar header. The
    original PCs still identify all operations and source continuations. -/
private def scalarPositions (size : Nat) (chosen : Loops.Selection) : Array Nat := Id.run do
  unless chosen.chosen.any (·.entersFrom none) do return #[]
  let mut positions := #[]
  let mut shift := 0
  for pc in [:size] do
    if (chosen.offerAt? pc).any (·.entersFrom none) then shift := shift + 1
    positions := positions.push (pc + shift)
  return positions

def Emitter.definition (emitter : Emitter) (tableWords : TableReader) (types : List String) : Result Source := do
  let plan := emitter.plan
  let fn := emitter.fn
  let observed := emitter.observed
  let selected := emitter.selected
  let proc := plan.proc
  let decl := proc.decl
  let table := fun name => (emitter.workers.find? (·.decl.name == name)).bind (·.octets)
  let scans := observed.tables.map fun _ scan =>
    (scan, (table scan.plan.accessor).get!)
  let paired := observed.strides.map fun _ stride =>
    (stride.pair, StridePairs.enter stride.pair arg (stride.exit.map fn.returnExit))
  let observeCursors := observed.strides.toList.any fun (_, stride) => stride.exit.isNone
  let predicates := observed.predicates
  let prefixes := Std.HashMap.ofList <| predicates.toList.filterMap fun (pc, action) =>
    match action with
    | .prefix p => some (pc,predicatePrefix pc p,plan.loops.info.membersAt pc)
    | .scan .. => none
  let validation := observed.validation
  let positions := scalarPositions proc.code.size selected
  let position := fun pc => if positions.isEmpty then pc else positions[pc]!
  let target := fun src dst =>
    if (selected.offerAt? dst).any (·.entersFrom (some src)) then position dst - 1 else position dst
  let plainEdges := paired.isEmpty && prefixes.isEmpty && validation.isEmpty
  let blocks (reads : ReadPlans) (edge : Edge) := do
    let prelude := fun src dst =>
      let record := (validation[dst]?).filter fun p => !p.action.total && src != p.back
      let prefixCode := (prefixes[dst]?).bind fun ((_,entry),members) =>
        if members.contains src then none else some entry
      let stride := (paired[dst]?).filter fun (pair,_) => src != pair.left.back && src != pair.right.back
      (record.map (recordValidation · fn)).getD "" ++ prefixCode.getD "" ++
        (stride.map Prod.snd).getD ""
    let relocated := if positions.isEmpty then edge else fun src dst => edge (position src) (target src dst)
    let enter := if plainEdges then relocated else fun src dst => prelude src dst ++ relocated src dst
    let mut lowered := #[]
    for h : i in [:proc.code.size] do
      let ins := proc.code[i]
      if !positions.isEmpty && (selected.offerAt? i).any (·.entersFrom none) then
        let gate := position i - 1
        let fallback : Block := ⟨edge gate (position i),[i],[]⟩
        let leave := fun src dst => prelude src dst ++ edge gate (target src dst)
        let fast ← match plan.loops.orderedAt? selected i, plan.loops.lanesAt? selected i,
            plan.loops.affineAt? selected i with
          | some ordered, _, _ => LoopOrdered.render emitter ordered leave fallback (selected.minimumTrips i)
          | _, some lanes, _ => do
            let some prefixCode := LoopLanes.render lanes (selected.minimumTrips i) | throw "unsupported selected Rust lanes"
            pure {fallback with code := prefixCode ++ "\n" ++ fallback.code}
          | _, _, some affine => affineLoop emitter affine leave fallback
          | _, _, _ => throw "missing selected Rust loop"
        -- A miss and a scalar tail bypass the guard. An exit into a
        -- different selected region goes through that region's own gate.
        let successors := fast.targets.map fun dst => if dst == i then position i else target i dst
        lowered := lowered.push {fast with targets := successors}
      let b ← match predicates[i]? with
        | some (.scan predicate reject terminal) => pure (predicateScan predicate reject terminal (enter i))
        | _ => emitter.block reads enter i ins
      let b : Block := match validation[i]? with
        | some r => if r.action.total then ⟨recordValidation r fn,[],[]⟩ else b
        | none => b
      lowered := lowered.push (if positions.isEmpty then b else {b with targets := b.targets.map (target i)})
    return lowered.toList
  let reads : ReadPlans := ⟨observed.windows,scans⟩
  let plain := if observed.windows.any Option.isSome then some (blocks {scans}) else none
  let body ← ControlFlow.render (blocks reads) plain
  -- Only the success-only carrier can return before earlier writes on a refusal.
  let minimum := match fn with | .entry (.success _) => LoadRuns.entryMinimum? proc | _ => none
  let guard := minimum.toList.map fun m =>
    s!"if v{m.source}.len() <= {LoadRuns.maximum m.group.reads}usize" ++ " { return None; }"
  let cached ← decl.tabulate.toList.mapM fun spec => do
    let rows ← tableWords decl.name spec
    return lookup ⟨spec.width,rows⟩ "v0" ("v0 = u64::from(value); return " ++ fn.result true ++ ";") ""
  let rootValidation := (validation[0]?).filter (!·.action.total)
  return ⟨String.intercalate "\n" (["#[allow(unused_assignments, unused_labels, unused_mut, unused_variables)]", "#[inline]",
    fn.signature decl types emitter.schema] ++ fn.locals decl emitter.values ++ guard ++ cached ++
    LoopOrdered.helpers (selected.chosen.filterMap fun o => plan.loops.orderedAt? selected o.entry) ++
    prefixes.toList.map (fun (_,(helper,_),_) => helper) ++ rootValidation.toList.map (recordValidation · fn) ++
    (prefixes[0]?).toList.map (fun ((_,entry),_) => entry) ++ (if paired.isEmpty then [] else [StridePairs.helper]) ++
    (if observeCursors then [StridePairs.prefixHelper] else []) ++
    (paired[0]?).toList.map Prod.snd ++ [body.code,"}"]),body.uses⟩

end Vive.Core.Rust
