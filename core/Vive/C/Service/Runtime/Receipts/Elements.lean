-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Receipts.Append

/-!
# Traversing and freeing a linked list

Each live node carries its own address, payload, and next pointer.
Redirecting a head preserves every linked suffix. Freeing a
distinct node preserves the remaining sequence.
-/
namespace Vive.C.Service.Runtime.Receipts

inductive Items (p : Pool α) : Option Nat → List (Node α) → Prop
  | nil : Items p none []
  | cons {x : Node α} (value : p.value x.address = some x.payload)
      (rest : Items p (p.link (.next x.address)) xs) : Items p (some x.address) (x::xs)

theorem Chain.items (chain : Chain p prev xs last) : Items p (p.link prev) xs := by
  induction chain with
  | nil _ null => rw [null]; exact .nil
  | cons _ ptr val _ ih => rw [ptr]; exact .cons val ih

namespace Items
variable {p : Pool α}

theorem redirect (chain : Items p start xs) (ptr : Option Nat) : Items (p.set .head ptr) start xs := by
  induction chain with
  | nil => exact .nil
  | cons val _ ih => exact .cons val ih

theorem erase {id : Nat} (chain : Items p start xs) (absent : id ∉ xs.map Node.address) :
    Items (p.erase id) start xs := by
  induction chain with
  | nil => exact .nil
  | @cons rest head val _ ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    exact .cons (by simpa [Pool.erase,Ne.symm absent.1] using val) (ih absent.2)

theorem allocate (chain : Items p start xs) (unused : p.fresh x.address) (rest : Option Nat) :
    Items (p.allocate x rest) start xs := by
  induction chain with
  | nil => exact .nil
  | @cons xs n val _ ih =>
    have ne : n.address ≠ x.address := fun h => by rw [h,unused] at val; cases val
    refine .cons (by simpa [Pool.allocate,ne] using val) ?_
    simpa [Pool.allocate,ne] using ih

end Items

def Pool.remove (p : Pool α) (id : Nat) := (p.set .head (p.link (.next id))).erase id

@[simp] theorem Pool.removed_head (p : Pool α) (id) : (p.remove id).link .head = p.link (.next id) := by
  simp [remove,erase]

@[simp] theorem Pool.removed_value (p : Pool α) (id i) :
    (p.remove id).value i = if i = id then none else p.value i := rfl

theorem Items.pop (chain : Items p (p.link .head) (x::xs)) (unique : x.address ∉ xs.map Node.address) :
    p.link .head = some x.address ∧ p.value x.address = some x.payload ∧
      Items (p.remove x.address) ((p.remove x.address).link .head) xs := by
  generalize h : p.link .head = start at chain
  cases chain with
  | cons value rest =>
    refine ⟨rfl,value,?_⟩
    rw [Pool.removed_head]
    exact (rest.redirect _).erase unique

def Pool.push (p : Pool α) (x : Node α) := (p.allocate x (p.link .head)).set .head (some x.address)

/-- The row receipt stack uses the same heap layout with a head
    insertion. Its new logical payload precedes the older epochs. -/
theorem Items.push (chain : Items p (p.link .head) xs) (empty : p.fresh x.address) :
    Items (p.push x) ((p.push x).link .head) (x::xs) := by
  unfold Pool.push
  rw [Pool.readAt]
  refine .cons (by simp) ?_
  simpa [Pool.set] using (chain.allocate empty (p.link .head)).redirect (some x.address)

end Vive.C.Service.Runtime.Receipts
