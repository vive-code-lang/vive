-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Objects.Group

namespace ViveProofs.Objects


open Vive.Core Reference

namespace Product

abbrev Part (fs : List ObjectShape) := {s // s ∈ fs} × Nat

def slots (align : Nat) (fs : List ObjectShape) : List (Part fs) :=
  fs.attach.zip (ObjectShape.product align fs).layout.offsets

abbrev shape (f : Part fs) := f.1.val
abbrev members (align : Nat) (fs : List ObjectShape) :=
  Group shape Prod.snd (ObjectShape.product align fs).layout.size 0 (slots align fs)

theorem law (children : members align fs) : Law (.product align fs) := by
  apply children.law
  · intro bs off
    rw [readObject.eq_def]
    change (Group.fields shape Prod.snd (slots align fs) bs off).bind (fun vs => some (Value.record vs)) = _
    cases Group.fields shape Prod.snd (slots align fs) bs off <;> rfl
  · intro bs off vs _
    rw [writeObject.eq_def]
    rfl

end Product

namespace Indexed

private theorem group (h : Law shape) (room : (first+n)*shape.layout.size ≤ limit) :
    Group (fun _ => shape) (fun i => i*shape.layout.size) limit (first*shape.layout.size) (List.range' first n) := by
  induction n generalizing first with
  | zero => exact .nil
  | succ n ih =>
    have enough : (first+1+n)*shape.layout.size ≤ limit := by
      simpa only [show first+1+n=first+(n+1) by omega] using room
    have tail := ih enough
    have next : (first+1)*shape.layout.size ≤ limit := by
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) enough
    rw [Nat.add_mul,Nat.one_mul] at tail next
    rw [List.range'_succ]
    exact .cons (Nat.le_refl _) next h tail

private theorem store (f : β → Nat → Value → β) (vs : List Value) (is : List Nat) (bs : β) :
    (vs.zip is).foldl (fun b (v,i) => f b i v) bs = (is.zip vs).foldl (fun b (i,v) => f b i v) bs := by
  induction vs generalizing bs is with
  | nil => cases is <;> rfl
  | cons _ _ ih => cases is <;> first | rfl | exact ih _ _

theorem law (child : Law e) (n : Nat) : Law (.array n e) := by
  let sh := fun (_ : Nat) => e
  let index := fun (i : Nat) => i*e.layout.size
  have children : Group sh index (ObjectShape.array n e).layout.size 0 (List.range n) := by
    rw [ObjectShape.layout,List.range_eq_range']
    simpa using group (first := 0) (n := n) child (Nat.le_refl _)
  apply children.law
  · intro bs off
    rw [readObject.eq_def]
    change (Group.fields sh index (List.range n) bs off).bind (fun vs => some (Value.record vs)) = _
    cases Group.fields sh index (List.range n) bs off <;> rfl
  · intro bs off vs len
    rw [writeObject.eq_def]
    change vs.zipIdx.foldl (fun b (v,i) => writeObject e b (off+i*e.layout.size) v) bs = _
    rw [List.zipIdx_eq_zip_range',len,List.length_range,←List.range_eq_range']
    exact store (fun b i v => writeObject e b (off+i*e.layout.size) v) vs (List.range n) bs

end Indexed

def Group.check (sh : α → ObjectShape) (off : α → Nat) (probe : (f : α) → Option (PLift (Law (sh f))))
    (limit lo : Nat) (fields : List α) : Option (PLift (Group sh off limit lo fields)) :=
  match fields with
  | [] => some ⟨.nil⟩
  | f::fs =>
    let next := off f + (sh f).layout.size
    if h : lo ≤ off f ∧ next ≤ limit then do
      let law ← probe f
      let tail ← check sh off probe limit next fs
      return ⟨.cons h.1 h.2 law.down tail.down⟩
    else none

/-- Read the actual object layout. Only products require an offset
    check; an array of any length has uniformly spaced elements. -/
def inspect (shape : ObjectShape) : Option (PLift (Law shape)) :=
  match shape with
  | .scalar t => some ⟨Scalar.law t⟩
  | .array n e => (inspect e).map fun c => ⟨Indexed.law c.down n⟩
  | .product k fs => do
    let fields ← Group.check Product.shape Prod.snd (fun (s : Product.Part fs) => inspect s.1.val)
      (ObjectShape.product k fs).layout.size 0 (Product.slots k fs)
    return ⟨Product.law fields.down⟩
termination_by sizeOf shape
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem s.1.property
    simp; omega

end ViveProofs.Objects
