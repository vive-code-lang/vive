-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Promises.Frame
import ViveProofs.Wire.Object

/-! Public frames compare by recursive data equality. Object order is
    the key order induced by the decoder and independent of tree shape. -/
namespace ViveProofs.Packages.Contracts.Frame
open Lean Vive.Compiler.Package

inductive Value where
  | null
  | flag (v : Bool)
  | number (n : JsonNumber)
  | text (name : String)
  | array (items : List Value)
  | object (fields : List (String × Value))

def read : Json → Value
  | .null => .null
  | .bool b => .flag b
  | .num n => .number n
  | .str s => .text s
  | .arr a => .array (a.toList.map fun x => read x)
  | .obj t => .object ((Promises.fields t).attach.map fun row => (row.val.1,read row.val.2))
termination_by j => sizeOf j
decreasing_by
  · simp_wf
    have h := Array.sizeOf_lt_of_mem (show x ∈ a by simpa using ‹x ∈ a.toList›)
    omega
  · exact Promises.field_size t row.val row.property

def entry (row : String × Json) := (row.1,read row.2)

theorem object (t : Promises.Tree) : read (.obj t) = .object ((Promises.fields t).map entry) := by
  rw [read]
  change Value.object ((Promises.fields t).attach.map (entry ∘ Subtype.val)) = _
  rw [←List.map_map,List.attach_map_subtype_val]

def Agree (before after : Json) := read before = read after

private theorem align (f : α → β) (xs ys : List α) (test : (x : α) → x ∈ xs → α → Bool)
    (exact_ : ∀ x m y, test x m y ↔ f x = f y) :
    Promises.together xs ys test ↔ xs.map f = ys.map f := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Promises.together]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Promises.together]
    | cons y ys =>
      simp only [Promises.together,Bool.and_eq_true,exact_,List.map_cons,List.cons.injEq]
      rw [ih _ _ (fun x m y => exact_ x (List.mem_cons_of_mem _ m) y)]

theorem same_iff (x y : Json) : Promises.same x y ↔ read x = read y := by
  cases x <;> cases y <;> simp [Promises.same,read]
  case arr.arr xs ys =>
    exact align read _ _ _ fun v _ w => same_iff v w
  case obj.obj xs ys =>
    have left := object xs
    have right := object ys
    rw [read,Value.object.injEq] at left right
    rw [left,right]
    exact align entry _ _ _ fun v _ w => by simp [entry,same_iff v.2 w.2]
termination_by sizeOf x
decreasing_by
  · simp_wf
    have h := Array.sizeOf_lt_of_mem (show v ∈ elems by simpa using ‹v ∈ elems.toList›)
    omega
  · apply Promises.field_size
    assumption

theorem compared (x y : Json) : Promises.same x y ↔ Agree x y := same_iff x y

theorem Agree.refl (x : Json) : Agree x x := rfl

theorem Agree.symm (h : Agree x y) : Agree y x := Eq.symm h

theorem Agree.trans (h : Agree x y) (g : Agree y z) : Agree x z := Eq.trans h g

theorem tree (j : Json) (h : Wire.Object.Valid j) :
    read j = .object (((Wire.Object.rows j).map entry).reverse) := by
  obtain ⟨t,rfl⟩ := Wire.Object.obtained h
  rw [object,Promises.fields,Wire.Object.fold,List.map_reverse]

theorem Agree.lookup (h : Agree old new) (l : Wire.Object.Valid old) (r : Wire.Object.Valid new)
    (hit : old.getObjVal? name = .ok v) : ∃ value, new.getObjVal? name = .ok value ∧ Agree v value := by
  rw [Agree,tree _ l,tree _ r,Value.object.injEq] at h
  have key : (name,read v) ∈ ((Wire.Object.rows old).map entry).reverse :=
    List.mem_reverse.mpr (List.mem_map.mpr ⟨_,(Wire.Object.get l).mp hit,rfl⟩)
  rw [h] at key
  obtain ⟨⟨k,item⟩,mem,id⟩ := List.mem_map.mp (List.mem_reverse.mp key)
  obtain ⟨rfl,same⟩ := Prod.mk.inj id
  exact ⟨item,(Wire.Object.get r).mpr mem,same.symm⟩

theorem Agree.field (h : Agree old new) (l : Wire.Object.Valid old) (r : Wire.Object.Valid new)
    (left : old.getObjVal? name = .ok x) (right : new.getObjVal? name = .ok y) : Agree x y := by
  obtain ⟨value,found,eq⟩ := h.lookup l r left
  cases Except.ok.inj (found.symm.trans right)
  exact eq



end ViveProofs.Packages.Contracts.Frame
