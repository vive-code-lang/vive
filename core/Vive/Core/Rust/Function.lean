-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Rust.Blocks
import Vive.Core.Rust.Records
import Vive.Core.Rust.StridePairs
import Vive.Core.Tabulate
import Vive.Core.Optimize.LoadRunPlan

/-! Lower one admitted Rust procedure using the shared optimizer plan. -/
namespace Vive.Core.Rust

def definition (schema : List Record) (program : Checked) (tables : PreparedTables) (workers : Workers) (fn : Function) (plan : Optimizer.Procedure) (types : List String) : Result Source := do
  let proc := plan.proc
  let decl := proc.decl
  let result (ok : Bool) := fn.returnValue ok ((fn.observed ok).map fun i => s!"v{i}")
  let emitter : BlockEmitter := ⟨schema,plan,workers,fn⟩
  let scans := proc.code.mapIdx fun i _ => do
    let plan ← plan.patterns.tableScans[i]?
    let callee ← workers.find? (·.decl.name == plan.accessor)
    let table ← callee.octets
    return (plan,table)
  let observation := Optimizer.FrameOutputs.mk fn.writebacks fn.observed
  let windows := observation.windows proc
  let pairs := plan.patterns.strides.map fun _ pair =>
    (pair, (pair.commonExit proc fn.observed).map fn.returnExit)
  let paired := pairs.map fun _ (pair, terminal) => (pair, StridePairs.enter pair arg terminal)
  let observeCursors := pairs.toList.any fun (_, _, terminal) => terminal.isNone
  let predicates := plan.patterns.predicates
  let prefixes := Std.HashMap.ofList <| predicates.toList.filterMap fun (pc,plan) =>
    if plan.rejections == .distinct then some (pc,predicatePrefix pc plan) else none
  let validation := observation.records proc
  let blocks (reads : ReadPlans) (edge : Edge) := do
    let enter := if paired.isEmpty && prefixes.isEmpty && validation.isEmpty then edge else fun src dst =>
      let record := (validation[dst]?).filter fun p => !p.action.total && src != p.back
      let prefixCode := if src < dst then (prefixes[dst]?).map Prod.snd else none
      let stride := (paired[dst]?).filter fun (pair,_) => src != pair.left.back && src != pair.right.back
      (record.map (recordValidation · fn)).getD "" ++ prefixCode.getD "" ++
        (stride.map Prod.snd).getD "" ++ edge src dst
    proc.code.toList.zipIdx.mapM fun (ins,i) => do
      let b ← match predicates[i]? with
        | some predicate => match predicate.rejections with
          | .one reject => pure (predicateScan predicate reject (predicate.terminal proc fn.writebacks reject) (enter i))
          | .distinct => emitter.block reads enter i ins
        | none => emitter.block reads enter i ins
      return match validation[i]? with
        | some plan => if plan.action.total then ⟨recordValidation plan fn,[],[]⟩ else b
        | none => b
  let reads : ReadPlans := ⟨windows,scans⟩
  let body ← ControlFlow.render (blocks reads) (if reads.used then some (blocks {}) else none)
  -- Only the success-only carrier can return before earlier writes on a refusal.
  let minimum := match fn with | .entry (.success _) => LoadRuns.entryMinimum? proc | _ => none
  let guard := minimum.toList.map fun m =>
    s!"if v{m.source}.len() <= {LoadRuns.maximum m.group.reads}usize" ++ " { return None; }"
  let cached ← decl.tabulate.toList.mapM fun spec => do
    let rows ← tables.words program decl.name spec
    return lookup ⟨spec.width,rows⟩ "v0" ("v0 = u64::from(value); return " ++ result true ++ ";") ""
  let rootValidation := (validation[0]?).filter (!·.action.total)
  return ⟨String.intercalate "\n" (["#[allow(unused_assignments, unused_labels, unused_mut, unused_variables)]", "#[inline]",
    fn.signature decl types schema] ++ fn.locals decl ++ guard ++ cached ++
    prefixes.toList.map (fun (_,helper,_) => helper) ++ rootValidation.toList.map (recordValidation · fn) ++
    (prefixes[0]?).toList.map Prod.snd ++ (if paired.isEmpty then [] else [StridePairs.helper]) ++
    (if observeCursors then [StridePairs.prefixHelper] else []) ++
    (paired[0]?).toList.map Prod.snd ++ [body.code,"}"]),body.uses⟩

end Vive.Core.Rust
