-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Schedule
import Vive.Core.Optimize.Loops.Lanes.Pitched
import Vive.Core.Optimize.Loops.Lanes

/-! Match a selected seed, update and final map across consecutive loops. -/
namespace Vive.Core.Loops

structure ColumnSeries (seed : Lanes.Plan p) where
  update : Lanes.Plan p
  tile : Lanes.SeededTile seed update
  finish : Lanes.TileFinish

/-- Match the recipe here so Lean shares the fallback across all other variants. -/
private def Selection.lanesAt? (choice : Selection p stored) (pc : Nat) : Option (Lanes.Plan p) :=
  match choice.implementationAt? pc with
  | some (.lanes plan) => some plan
  | _ => none

/-- Look only below the row header that follows a selected copy. A checked
    update can be safe across the fitted series even when its isolated
    floating-point loop has no lane offer. Require the selected final map. -/
def Plans.columns? (plans : Plans p stored) (effects : EffectPlan) (choice : Selection p stored)
    (seed : Lanes.Plan p) : Option (ColumnSeries seed) := do
  let parent ← seed.nextRows?
  guard (!choice.covered parent)
  let rows ← plans.info.atHeader? parent
  rows.children.findSome? fun h => do
    let update ← (choice.lanesAt? h).orElse fun _ => do
      let inner ← plans.info.atHeader? h
      guard (inner.members.any fun pc => p.code[pc]! matches .step (.scalar _ (.binary ..)) ..)
      let f ← plans.facts[plans.info.directOwners[h]!]?
      Lanes.compile? effects p h inner.members (Lanes.unitCursors f)
    let tile ← seed.seededTile? update parent
    let last ← tile.nextMap?
    let next ← choice.lanesAt? last
    let finish ← tile.finish? next
    return ⟨update,tile,finish⟩

end Vive.Core.Loops
