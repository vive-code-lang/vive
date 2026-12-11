-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.FromToJson

/-! A JSON field or array element is smaller than its enclosing value.
    Recursive readers use that fact without a nesting limit. -/
namespace Vive.JsonInput
open Lean

private abbrev Tree := RBNode String (fun _ => Json)

private theorem smaller (tree : Tree) (hit : tree.find compare k = some v) : sizeOf v < sizeOf tree := by
  induction tree with
  | leaf => simp [RBNode.find] at hit
  | node c l key value r left right =>
    simp only [RBNode.find] at hit
    cases h : compare k key
    · simp [h] at hit
      have := left hit
      simp; omega
    · simp [h] at hit
      subst v
      simp; omega
    · simp [h] at hit
      have := right hit
      simp; omega

private def field : Json → String → Option Json
  | .obj tree,n => tree.find compare n
  | _,_ => none

private theorem field_lt (hit : field j n = some v) : sizeOf v < sizeOf j := by
  cases j <;> try contradiction
  rename_i tree
  have := smaller tree hit
  simp; omega

abbrev Part (j : Json) := {v : Json // sizeOf v < sizeOf j}

def member (j : Json) (key : String) : Option (Part j) :=
  match h : field j key with
  | none => none
  | some v => some ⟨v,field_lt h⟩

def Part.field (p : Part j) (key : String) : Option (Part j) :=
  (member p.val key).map fun child => ⟨child.val,Nat.lt_trans child.property p.property⟩

def Part.get [FromJson α] (p : Part j) (key : String) : Option α :=
  (JsonInput.field p.val key).bind fun v => (fromJson? v).toOption

private theorem item_lt {xs : Array Json} (m : v ∈ xs.toList) : sizeOf v < sizeOf (Json.arr xs) := by
  have := Array.sizeOf_lt_of_mem (Array.mem_toList.mp m)
  simp; omega

@[specialize] def Part.mapArray [Monad m] (p : Part j) (read : Part j → m α)
    (invalid : m (List α)) : m (List α) :=
  match eq : p.val with
  | .arr args => args.toList.attach.mapM fun t => read ⟨t.val,Nat.lt_trans (item_lt t.property) (eq ▸ p.property)⟩
  | _ => invalid

def Part.arguments (p : Part j) (read : Part j → Option α) : Option (List α) :=
  p.mapArray read none

def Part.child (p : Part j) (key : String) (read : Part j → Option α) : Option α :=
  (p.field key).bind read

end Vive.JsonInput
