-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Route

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open Linear (NoLocals)
open Interleaving (gather)

theorem splitLeft (all : f = plus l (plus r parked)) (one : f = plus l left) :
    left = plus r parked := by
  funext k
  have eq := congrFun (one.symm.trans all) k
  unfold plus at *
  omega

theorem plus_swap (l r parked : Counts) : plus l (plus r parked) = plus r (plus l parked) :=
  funext fun _ => Nat.add_left_comm _ _ _

theorem launch {fork : Parallel.Site} (l : Route d lp.decl fork.left.slots []) (r : Route d rp.decl fork.right.slots [])
    (lc : ClosedOver d s fork.left.slots) (rc : ClosedOver d s fork.right.slots)
    (lf : NoLocals lp.decl (entrySlots lp (gather s fork.left)))
    (rf : NoLocals rp.decl (entrySlots rp (gather s fork.right))) :
    count d s = plus (count lp.decl (entrySlots lp (gather s fork.left)))
      (plus (count rp.decl (entrySlots rp (gather s fork.right)))
        (count d (moveArgs s (fork.left.slots ++ fork.right.slots)))) := by
  have copied : gather (moveArgs s fork.left.slots) fork.right = gather s fork.right := by
    unfold gather
    apply congrArg List.toArray
    apply List.map_congr_left
    intro i hit
    have away : i ∉ fork.left.slots := fun h => (List.pairwise_append.mp fork.separate).2.2 _ h _ hit rfl
    simp [moveArgs_value,away]
  rw [l.entered lc (prepare_empty _ _) lf]
  rw [←copied] at rf
  rw [r.entered (rc.move fork.left.slots) (prepare_empty _ _) rf]
  unfold gather at copied
  rw [copied]
  simp only [gather,moveArgs,List.foldl_append]

theorem joined {fork : Parallel.Site} (l : Route d lp fork.left.slots []) (r : Route d rp fork.right.slots [])
    (lf : NoLocals lp xs) (rf : NoLocals rp ys) (width : s.size = d.slots.length)
    (valid : Ledger tags m (plus (count lp xs) (plus (count rp ys)
      (plus (count d (moveArgs s (fork.left.slots ++ fork.right.slots))) other)))) :
    let saved := moveArgs s (fork.left.slots ++ fork.right.slots)
    count d (restoreArgs (restoreArgs saved fork.left.slots xs) fork.right.slots ys) =
      plus (count lp xs) (plus (count rp ys) (count d saved)) := by
  let saved := moveArgs s (fork.left.slots ++ fork.right.slots)
  let mid := restoreArgs saved fork.left.slots xs
  let a := count lp xs
  let b := count rp ys
  let c := count d saved
  change Ledger tags m (plus a (plus b (plus c other))) at valid
  have total : Ledger tags m (plus c (plus a (plus b other))) := by
    rw [plus_swap c,plus_swap c]; exact valid
  have size : saved.size = d.slots.length := (moveArgs_size _ _).trans width
  have absent : ∀ i ∈ fork.left.slots, saved[i]! = none :=
    fun i hit => cleared _ _ i (List.mem_append_left _ hit)
  have left : count d mid = plus a c := l.publish (total.closedOver absent) absent size lf (parents := []) (fun _ _ => rfl)
  have ledger : Ledger tags m (plus (count d mid) (plus b other)) := by
    rw [left,plus_assoc,plus_swap c]; exact valid
  have vacant_ : ∀ i ∈ fork.right.slots, mid[i]! = none := by
    intro i hit
    have away : i ∉ fork.left.slots := fun h => (List.pairwise_append.mp fork.separate).2.2 _ h _ hit rfl
    rw [CallInventory.value_eq_join,Range.restore_unpassed _ _ _ _ away,←CallInventory.value_eq_join]
    exact cleared _ _ i (List.mem_append_right _ hit)
  have span : mid.size = d.slots.length := (restoreArgs_size _ _ _).trans size
  have result := r.publish (ledger.closedOver vacant_) vacant_ span rf (parents := []) (fun _ _ => rfl)
  change count d (restoreArgs mid fork.right.slots ys) = _
  change count d (restoreArgs mid fork.right.slots ys) = plus b (count d mid) at result
  rw [result,left,plus_swap]

end Vive.Core.Reference.Ownership.Arena.Scoped
