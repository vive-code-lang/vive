-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

/-- Field slots are allocated after their parent. This ordering makes
    recursive packing and unpacking finite, including nested products. -/
structure Plan where
  products : List Product := []
  forward : ∀ p ∈ products, ∀ i ∈ p.fields, p.parent < i := by simp

instance : Inhabited Plan := ⟨{}⟩

def Plan.append (plan : Plan) (p : Product) (fresh : ∀ i ∈ p.fields, p.parent < i) : Plan :=
  ⟨plan.products ++ [p], List.forall_mem_append.mpr ⟨plan.forward, by simpa using fresh⟩⟩

def Plan.remaining (plan : Plan) (i : Nat) :=
  (plan.products.map Product.parent).max?.getD 0 + 1 - i

theorem Plan.child_lt {plan : Plan} (found : plan.products.find? (·.parent == i) = some p)
    (member : j ∈ p.fields) : plan.remaining j < plan.remaining i := by
  have part := List.mem_of_find?_eq_some found
  have bound := List.le_max?_getD_of_mem (k := 0) (List.mem_map_of_mem (f := Product.parent) part)
  have chosen := List.find?_some found
  have eq : p.parent = i := eq_of_beq chosen
  have next := plan.forward p part j member
  unfold remaining
  omega

def parts (plan : Plan) (i : Nat) (pack : Bool) : List Op :=
  match found : plan.products.find? (·.parent == i) with
  | none => []
  | some p =>
    let children := p.fields.attach.flatMap (fun child => parts plan child.val pack)
    if pack then children ++ [.pack i p.fields] else .unpack i p.fields :: children
termination_by plan.remaining i
decreasing_by exact Plan.child_lt found child.property

end Vive.Core.Check.PlaceOperands
