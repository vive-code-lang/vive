-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Assets

/-! Track all assets in the shared queue, its one-element
    descriptor and the result arena. Each claimed job moves
    its assets into a callback and transfers the returned
    payload into the result slot under the same index. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Ownership (Asset Balance)
open Lane (Accepts computes suitable)
open Claim (Request)
variable {f : Dialogue.Method p dst} {r : Request}

private theorem removed (a : Asset) (got : r.ok) : a.value r.original = a.value r.rest + a.value r.item := by
  have hi := (Request.precondition.mp got).1
  have nz : 0 < r.jobs.size := of_decide_eq_true hi
  have split_ : r.jobs = r.jobs.pop.push r.item := by
    have last : r.jobs.back! = r.item := by
      have h : r.jobs.size - 1 < r.jobs.size := by omega
      simp [Array.back!,Request.item,Array.back?,h,getElem!_pos r.jobs (r.jobs.size-1) h]
    rw [←last]; exact Array.eq_push_pop_back!_of_size_ne_zero (by omega)
  have x : r.original = Value.buffer r.capacity (r.jobs.pop.push r.item) := congrArg (Value.buffer r.capacity) split_
  simp [x,Request.rest,Nat.add_assoc]

private theorem placed (a : Asset) (h : Lane.Answer act r ok v m) :
    a.value (published (Lane.advance r ok v m)) = a.value (published r) + a.value v := by
  have vacant := (Request.account h.claimed).2.2.2.1
  have inside := (Array.getElem?_eq_some_iff.mp vacant).1
  have bound : r.index.toNat < (results r).size := by simp [results,Destination.finish,inside]
  have old : (results r)[r.index.toNat]! = none := by
    have before := (Array.getElem?_eq_some_iff.mp vacant).2
    rw [getElem!_pos (results r) _ bound]
    simp [results,Destination.finish,before]
  let item := some (Lane.outcome ok v)
  have new_ : results (Lane.advance r ok v m) = (results r).set! r.index.toNat item := by
    simp [results,Destination.finish,h.published,Array.set!_eq_setIfInBounds,item]
  have cost := a.set _ bound item
  rw [old] at cost
  have next : a.frame (results (Lane.advance r ok v m)) = a.frame (results r) + a.value v := by
    rw [new_]
    simpa [item,Lane.outcome] using cost
  simp only [published,Asset.indexed,next]
  simp [new_,Array.set!_eq_setIfInBounds,Nat.add_assoc]

private theorem released (a : Asset) (got : r.ok) : a.released r.final = a.released r.memory := by
  rw [Request.final,if_pos got]; cases a <;> rfl

private theorem held_ (a : Asset) (got : r.ok) : a.held r.final = a.held r.memory := by
  rw [Request.final,if_pos got]; cases a <;> rfl

private theorem source (got : r.ok) : r.final.owners = r.memory.owners := by rw [Request.final,if_pos got]; rfl

private theorem move (w : Lane.Worker prog f) (h : Lane.Answer (computes f) r ok v m)
    (valid : Accepts (suitable f) r) (funds : inventory r .capacity ≤ r.memory.held) :
    Balance (inventory r) r.memory (inventory (Lane.advance r ok v m)) (Lane.advance r ok v m).memory := by
  have enough : Asset.capacity.value r.item ≤ r.final.held := by
    rw [Request.final,if_pos h.claimed]
    change _ ≤ r.memory.held
    rw [inventory,removed _ h.claimed] at funds
    omega
  obtain ⟨ids,step⟩ := effect w (valid.last h.claimed) enough h.work
  rw [source h.claimed] at ids
  refine ⟨ids,fun a => ?_⟩
  have before := step a
  dsimp only at before
  rw [released _ h.claimed,held_ _ h.claimed] at before
  have rel : a.released (Lane.advance r ok v m).memory = a.released m := by cases a <;> rfl
  have kept : a.held (Lane.advance r ok v m).memory = a.held m := by cases a <;> rfl
  have shrunk : (Lane.advance r ok v m).original = r.rest := rfl
  simp only [inventory,placed _ h,removed _ h.claimed,rel,kept,shrunk]
  omega

theorem accounted (w : Lane.Worker prog f) (h : Lane.History (computes f) r flag xs t d)
    (valid : Accepts (suitable f) r) (funds : inventory r .capacity ≤ r.memory.held) :
    Balance (inventory r) r.memory (inventory t) t.memory := by
  induction h with
  | nil => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | next job _ ih =>
    have paid := move w job valid funds
    exact paid.trans (ih valid.next (paid.funded funds))

end Vive.Core.Reference.Library.TaskGroup.Group
