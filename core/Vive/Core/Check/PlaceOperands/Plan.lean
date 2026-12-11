-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.Core.IR.Operation

/-! Each opened product has a partition of later slots. Traverse children
    before their parent to pack, and after their parent to unpack. -/
namespace Vive.Core.Check.PlaceOperands

/-- Each opened product is a partition of its original storage. The leaf slots
    use ordinary per-edge custody, including until a consumed field is refilled. -/
structure Product where
  parent : Nat
  fields : List Nat
  deriving Inhabited, Repr

/-- Products retain exposure order. The parent index selects the first
    partition for a slot. Children occur after their parent in the frame,
    making recursive packing and unpacking finite. -/
structure Plan where
  products : Array Product := #[]
  byParent : Std.HashMap Nat Product := {}
  first : ∀ i, byParent[i]? = products.toList.find? (·.parent == i) := by simp
  forward : ∀ p ∈ products.toList, ∀ i ∈ p.fields, p.parent < i := by simp

instance : Inhabited Plan := ⟨{}⟩

@[inline] def Plan.product? (plan : Plan) (i : Nat) := plan.byParent[i]?

theorem Plan.product?_eq (plan : Plan) (i : Nat) :
    plan.product? i = plan.products.toList.find? (·.parent == i) := plan.first i

theorem Plan.located {plan : Plan} (hit : plan.product? i = some p) :
    p.parent = i ∧ p ∈ plan.products.toList := by
  rw [product?_eq] at hit
  have selected := List.find?_some hit
  exact ⟨eq_of_beq selected,List.mem_of_find?_eq_some hit⟩

@[inline] def Plan.contains (plan : Plan) (i : Nat) := plan.byParent.contains i

theorem Plan.contains_eq (plan : Plan) (i : Nat) :
    plan.contains i = plan.products.toList.any (·.parent == i) := by
  unfold contains
  rw [Std.HashMap.contains_eq_isSome_getElem?,plan.first,Bool.eq_iff_iff]
  simp only [List.find?_isSome,List.any_eq_true]

def Plan.append (plan : Plan) (p : Product) (fresh : ∀ i ∈ p.fields, p.parent < i) : Plan where
  products := plan.products.push p
  byParent := plan.byParent.insertIfNew p.parent p
  first i := by
    have add := Analysis.Associations.lookup_extend plan.byParent [(p.parent,p)] i
    change (plan.byParent.insertIfNew p.parent p)[i]? = _ at add
    rw [add,plan.first,Array.push_toList,List.find?_append]
    simp [List.lookup_cons,List.find?_cons,Bool.beq_comm]
  forward := by
    rw [Array.push_toList,List.forall_mem_append]
    exact ⟨plan.forward,by simpa using fresh⟩

def Plan.remaining (plan : Plan) (i : Nat) :=
  (plan.products.toList.map Product.parent).max?.getD 0 + 1 - i

theorem Plan.child_lt {plan : Plan} (found : plan.product? i = some p)
    (member : j ∈ p.fields) : plan.remaining j < plan.remaining i := by
  obtain ⟨eq,part⟩ := Plan.located found
  have bound := List.le_max?_getD_of_mem (k := 0) (List.mem_map_of_mem (f := Product.parent) part)
  have next := plan.forward p part j member
  unfold remaining
  omega

def parts (plan : Plan) (i : Nat) (pack : Bool) : List Op :=
  match found : plan.product? i with
  | none => []
  | some p =>
    let children := p.fields.attach.flatMap (fun child => parts plan child.val pack)
    if pack then children ++ [.pack i p.fields] else .unpack i p.fields :: children
termination_by plan.remaining i
decreasing_by exact Plan.child_lt found child.property

end Vive.Core.Check.PlaceOperands
