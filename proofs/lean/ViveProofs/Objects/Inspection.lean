-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Parts
import ViveProofs.Objects.Aggregate

/-! Positive product alignments give ordered, disjoint fields.
    Every such layout passes the storage-law inspection. -/
namespace ViveProofs.Objects
open Vive.Core
open Vive.Core.Reference
open ObjectCodec (aligned Ordered)

private theorem group {sh : α → ObjectShape} {off : α → Nat} {xs : List α}
    (order : Ordered lo hi (xs.map fun x => (sh x, off x)))
    (probe : (x : α) → Option (PLift (Law (sh x)))) (available : ∀ x ∈ xs, (probe x).isSome) :
    (Group.check sh off probe hi lo xs).isSome := by
  induction xs generalizing lo with
  | nil => rfl
  | cons x xs ih =>
    have child := available x (.head _)
    have rest := ih order.2 (fun y m => available y (.tail _ m))
    have bounds : lo ≤ off x ∧ off x + (sh x).layout.size ≤ hi := ⟨order.1,order.2.bound⟩
    obtain ⟨u,hit⟩ := Option.isSome_iff_exists.mp child
    obtain ⟨v,next⟩ := Option.isSome_iff_exists.mp rest
    simp [Group.check,bounds,hit,next]

theorem inspected {s : ObjectShape} (ok : aligned s) : (inspect s).isSome := by
  cases e : s with
  | scalar t => rw [inspect]; rfl
  | array n child =>
    rw [e,aligned] at ok
    rw [inspect]; simpa using inspected ok
  | product a fs =>
    rw [e] at ok
    have order := (ObjectCodec.geometry ok).2
    rw [ObjectCodec.product_parts] at order
    simp only [aligned,Bool.and_eq_true,List.all_eq_true] at ok
    let probe := fun (x : Product.Part fs) => inspect x.1.val
    have available : ∀ x ∈ Product.slots a fs, (probe x).isSome :=
      fun x _ => inspected (ok.2 x.1 (by simp))
    have ready := group (xs := Product.slots a fs) (sh := Product.shape) (off := Prod.snd) order probe available
    obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp ready
    rw [inspect]
    change (Group.check Product.shape Prod.snd probe _ _ _ >>= _).isSome
    rw [hit]; rfl
termination_by sizeOf s
decreasing_by
  · simp [e]; omega
  · have := List.sizeOf_lt_of_mem x.1.property
    simp [e]; omega

theorem lawful {s : ObjectShape} (ok : aligned s) : Law s := ((inspect s).get (inspected ok)).down

end ViveProofs.Objects
