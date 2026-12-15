-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Receipts
import Vive.Core.Reference.FrameOccupancy.Moving

namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Activation Task World)
open Ownership (Asset Balance)

noncomputable def held (t : Task) (a : Asset) := a.frame (contents t)

noncomputable def total (bond : σ → Asset → Nat) (task : Task) (host : σ) (a : Asset) :=
  held task a + bond host a

private theorem append (a : Asset) (l r : Slots) : a.frame (l ++ r) = a.frame l + a.frame r := by
  simp [Asset.frame]

theorem heldSlots_weight (a : Asset) (slots : Slots) (stack : List Machine.Continuation) :
    a.frame (heldSlots slots stack) = a.frame slots + weight (fun k => a.frame k.caller.slots) stack := by
  induction stack generalizing slots with
  | nil => simp [heldSlots]
  | cons k ks ih => rw [heldSlots,ih,append,weight.cons,Nat.add_assoc]

theorem joining (a : Asset) (k : Activation) (l r : Task) :
    held (.joining k site cut l r) a = held l a + held r a + held (.active k) a := by
  simp [held,contents,heldSlots_weight,append,Nat.add_assoc]

/-- Launch partitions actual owner IDs, opaque handles and reserved
    capacity, including all values nested in a record or collection. -/
theorem splitHoldings (a : Asset) (site : Parallel.Site) (caller : Activation)
    (valid : ∀ i ∈ site.left.slots ++ site.right.slots, i < caller.frame.slots.size) :
    held (.active caller) a = held (.active (suspend caller site)) a +
      a.frame (gather caller.frame.slots site.left) + a.frame (gather caller.frame.slots site.right) := by
  have cut := a.move caller.frame.slots site.separate valid
  simp only [held,contents,heldSlots_weight,suspend,gather,Asset.gathered,weight.append] at *
  omega

theorem validArms {a : Activation} (input : Began source p names q args) (safe : Control p names mode)
    (here : Current p policy q args a.frame a.stack) (site : Parallel.site a.frame.proc a.frame.pc = .ok gate)
    (lf : Machine.findProc p gate.left.name = .ok left) (rf : Machine.findProc p gate.right.name = .ok right) :
    ∀ i ∈ gate.left.slots ++ gate.right.slots, i < a.frame.slots.size := by
  have body := (input.current safe here).1
  obtain ⟨_,_,⟨_,l⟩,⟨_,r,_⟩⟩ := ParallelReturn.site_calls _ _ _ site
  rw [(input.frame here).1.1]
  intro i member
  rcases List.mem_append.mp member with h|h
  · exact (body.calls l (found lf)).2.1 i h
  · exact (body.calls r (found rf)).2.1 i h

theorem extend_left (step : Balance (total bond l before) m (total bond child after) n) :
    Balance (total bond (.joining a f cut l r) before) m (total bond (.joining a f cut child r) after) n := by
  refine ⟨step.1,fun asset => ?_⟩
  have := step.2 asset
  simp only [total,joining] at *
  omega

theorem extend_right (step : Balance (total bond r before) m (total bond child after) n) :
    Balance (total bond (.joining a f cut l r) before) m (total bond (.joining a f cut l child) after) n := by
  refine ⟨step.1,fun asset => ?_⟩
  have := step.2 asset
  simp only [total,joining] at *
  omega

/-- Installing two exits cannot duplicate or lose the values of either
    worker, because the second transfer does not take the first one's slots. -/
theorem gatherReturns (a : Asset) (site : Parallel.Site) (s xs ys : Slots)
    (valid : ∀ i ∈ site.left.slots ++ site.right.slots, i < s.size)
    (left : a.frame (restoreArgs (moveArgs s site.left.slots) site.left.slots xs) =
      a.frame (moveArgs s site.left.slots) + a.frame xs)
    (right : ∀ slots : Slots, slots.size = s.size →
      a.frame (restoreArgs (moveArgs slots site.right.slots) site.right.slots ys) =
        a.frame (moveArgs slots site.right.slots) + a.frame ys) :
    let parked := moveArgs s (site.left.slots ++ site.right.slots)
    a.frame (restoreArgs (restoreArgs parked site.left.slots xs) site.right.slots ys) =
      a.frame parked + a.frame xs + a.frame ys := by
  dsimp only
  let first := restoreArgs (moveArgs s site.left.slots) site.left.slots xs
  have size : first.size = s.size := by simp [first,restoreArgs_size,moveArgs_size]
  have sibling : weight (fun i => a.slot first[i]!) site.right.slots = weight (fun i => a.slot s[i]!) site.right.slots := by
    unfold weight
    apply congrArg List.sum
    apply List.map_congr_left
    intro i member
    have keep := (ParallelReturn.sibling_captures site s xs ys).1 i member
    simp only [CallInventory.value_eq_join,first,keep]
  obtain ⟨l,r,_⟩ := List.pairwise_append.mp site.separate
  have before := a.move s site.separate valid
  rw [weight.append] at before
  have leftMove := a.move s l (fun i h => valid i (List.mem_append.mpr (.inl h)))
  have rightMove := a.move first r (fun i h => size.symm ▸ valid i (List.mem_append.mpr (.inr h)))
  rw [sibling] at rightMove
  rw [ParallelReturn.joined_slots,show restoreArgs (moveArgs s site.left.slots) site.left.slots xs = first from rfl,right first size]
  change a.frame first = _ at left
  omega

theorem joinedHoldings (a : Asset) (site : Parallel.Site) (caller : Activation)
    (valid : ∀ i ∈ site.left.slots ++ site.right.slots, i < caller.frame.slots.size)
    (left : Forest source p names policy lp (gather caller.frame.slots site.left) (.returned (.returned l xs) lh lb))
    (right : Forest source p names policy rp (gather caller.frame.slots site.right) (.returned (.returned r ys) rh rb)) :
    held (.active (joined caller site l r xs ys banks)) a =
      held (.active (suspend caller site)) a + a.frame xs + a.frame ys := by
  have free {f : CheckedProc} {arm : Parallel.Arm} {tag : Bool} {out : Slots} {auth bs}
      (exit : Forest source p names policy f (gather caller.frame.slots arm) (.returned (.returned tag out) auth bs)) :
      ∀ i, arm.slots.length ≤ i → a.slot out[i]! = 0 := by
    cases exit with
    | done input path =>
      have arity : arm.slots.length = f.decl.args.length := by simpa [gather] using input.valid.arity
      exact fun _ past => (input.exit path).free a (arity ▸ past)
  obtain ⟨l,r,_⟩ := List.pairwise_append.mp site.separate
  have exactSize := gatherReturns a site _ xs ys valid
    (a.restore _ _ _ l (fun i h => valid i (List.mem_append.mpr (.inl h))) (free left))
    (fun s size => a.restore s _ _ r (fun i h => size.symm ▸ valid i (List.mem_append.mpr (.inr h))) (free right))
  simp only [held,contents,heldSlots_weight,joined,suspend,exactSize]
  omega

theorem Receipt.balanceOfCapture {r : Request p actor} (receipt : Receipt driver r m before out after)
    (capture : Ownership.Capture p.records r.callee.decl actor.frame.slots r.xs r.actual r.parents)
    (accounted : Accounted driver p bond) :
    Balance (total bond (.active actor) before) m (total bond (.active (r.resume out)) after) out.mem := by
  have ret := receipt.supplied.1 r.typed
  have frame := receipt.confined.frame
  have heldEq (a : Asset) : a.held out.mem = a.held m := by rw [frame]; cases a <;> rfl
  have releases (a : Asset) : a.released out.mem = a.released m := by rw [frame]; cases a <;> rfl
  refine ⟨by rw [frame]; exact Nat.le_refl _,fun asset => ?_⟩
  have credit := accounted.call _ _ _ _ _ _ receipt asset
  have enter := capture.entered asset
  have leave := capture.returned asset ret
  simp only [total,held,contents,heldSlots_weight,Request.resume,Provider.resume,heldEq,releases,leave]
  omega

theorem Receipt.balance {r : Request p actor} (receipt : Receipt driver r m before out after)
    (input : Began source p names q args)
    (atPC : Current p policy q args actor.frame actor.stack) (accounted : Accounted driver p bond) :
    Balance (total bond (.active actor) before) m (total bond (.active (r.resume out)) after) out.mem := by
  obtain ⟨_,_,foundRoot,⟨cert⟩⟩ := input.body
  exact receipt.balanceOfCapture (cert.called foundRoot input.valid atPC.typed r.site r.found r.prepared) accounted

end Vive.Core.Reference.Interleaving.Hosted
