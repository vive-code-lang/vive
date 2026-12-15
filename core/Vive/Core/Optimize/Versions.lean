-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.PatternSteps
import Vive.Core.SlotTable
import Vive.Core.Optimize.Versions.Plan
import Vive.Core.Optimize.Elision.Flow
import Vive.Core.Optimize.Loops.Summary

namespace Vive.Core.Optimizer

open Vive.Analysis

private def clonable : Instr → Bool
  | .jump _ | .ret _ => true
  | .step op .. => (op matches .set .. | .countZeros .. | .bin .. | .cmp .. | .load .. | .store .. | .drop .. | .clear ..)
  | _ => false

/-- Only instructions reached in the guarded copy can benefit from it. An
    opaque instruction resumes at its original PC, even inside a natural loop. -/
private def reachable (p : CheckedProc) (r : Loops.Region) (first : Nat) (iteration : Bool) : Std.HashSet Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut queue := [first]
  while true do
    let pc :: rest := queue | break
    queue := rest
    if (iteration && pc == r.header) || !r.contains pc || seen.contains pc then continue
    let ins := p.code[pc]!
    unless clonable ins do continue
    seen := seen.insert pc
    queue := Instr.successors ins ++ queue
  return seen

private def versions (p : CheckedProc) (slots : Array Slot) (proved : Nat → Bool)
    (r : Loops.Region) (accesses : Array Nat) : List (Version p) := Id.run do
  let pc := r.header
  let some ⟨.step (.cmp cmp a b) yes no,code⟩ := p.instruction? pc | return []
  let live := p.occupiedAt pc
  -- Guarded spans may omit an access that is reachable in this copy.
  let candidates := accesses.filterMap fun k => do
    let addr ← p.code[k]?.bind Access.atInstr
    guard (addr.width == 1 && !proved k && live addr.owner && (slots[addr.owner]?).any (·.ty == .owner))
    return (k,addr)
  let version (iteration reversed : Bool) : Option (Version p) := do
    match operands : LoopVersion.ordered reversed a b with
    | (.reg i,limit) =>
      have source : let args := LoopVersion.ordered reversed (.reg i) limit
          p.code[pc]? = some (.step (.cmp cmp args.1 args.2) yes no) := by
        cases reversed <;> simp_all [LoopVersion.ordered]
      if let .reg j := limit then guard (live j)
      guard (live i && limit != .reg i)
      let taken := if LoopVersion.prefixArm cmp reversed then yes else no
      let first := if iteration then taken else pc
      guard (r.contains taken && taken != pc)
      unless iteration do guard (!r.contains yes)
      let possible := candidates.filter fun (_,addr) => addr.index == .reg i
      let needed := if iteration then 2 else 1
      guard (possible.size ≥ needed)
      let reached := reachable p r first iteration
      let owners := possible.toList.filterMap fun (k,addr) => if reached.contains k then some addr.owner else none
      let g ← (show Option { g : Guard // Admission p pc first g } from do
        if isIteration : iteration then
          guard (owners.length ≥ 2)
          let g : LoopVersion.Guard := ⟨i,limit,owners.eraseDups⟩
          return ⟨.iteration g,.iteration g cmp reversed yes no source
            (by simp [first,taken,isIteration])⟩
        else
          let owner ← owners.head?
          if entry : reversed = false ∧ cmp = .eq then
            let g : RangeVersion.Guard := ⟨i,limit,owner⟩
            return ⟨.entry g,.entry g yes no
              (by simpa [entry.1,entry.2,LoopVersion.ordered,g] using source)
              (by simp [first,isIteration])⟩
          none)
      -- Only word loads and stores are clonable stream sites.
      let claims := accesses.filter reached.contains
      let region := Loops.Projection.ofSet first reached
      let sites := Elision.selectSites p .opaque (g.val.scope region) {} claims
      let count := claims.countP fun k => !proved k && sites.pcs.contains k
      guard (count ≥ needed)
      return ⟨pc,region,g.val,g.property,sites⟩
    | _ => none
  return (version true false).toList ++ (version true true).toList ++ (version false false).toList

/-- Each header offers its own guarded version. The solver, cost model and
    emitted copy traverse the same program counters. -/
def loopVersions (info : Loops.Info p) (facts : Array (Loops.Facts p)) (layout : Thunk (SlotTable p))
    (proved : Nat → Bool) : List (Version p) :=
  if info.regions.isEmpty then [] else
    let slots := layout.get.val
    if !slots.any (·.ty == .owner) then [] else
      info.regions.toList.flatMap fun r =>
      versions p slots proved r facts[info.directOwners[r.header]!]!.sites

end Vive.Core.Optimizer
