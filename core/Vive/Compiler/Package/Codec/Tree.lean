-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.FromToJson

/-! Recursive package values. Child readers have a smaller input,
    so type, layout and instruction trees decode by well-founded recursion. -/
namespace Vive.Compiler.Package.TreeCodec
open Lean

def object (name : String) (fields : List (String × Json)) := Json.mkObj [(name,Json.mkObj fields)]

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

private def member (j : Json) (key : String) : Option (Part j) :=
  match h : field j key with
  | none => none
  | some v => some ⟨v,field_lt h⟩

def Part.field (p : Part j) (key : String) : Option (Part j) :=
  (member p.val key).map fun child => ⟨child.val,Nat.lt_trans child.property p.property⟩

def Part.get [FromJson α] (p : Part j) (key : String) : Option α :=
  (TreeCodec.field p.val key).bind fun v => (fromJson? v).toOption

private theorem item_lt {xs : Array Json} (m : v ∈ xs.toList) : sizeOf v < sizeOf (Json.arr xs) := by
  have := Array.sizeOf_lt_of_mem (Array.mem_toList.mp m)
  simp; omega

def Part.arguments (p : Part j) (read : Part j → Option α) : Option (List α) :=
  match eq : p.val with
  | .arr args => args.toList.attach.mapM fun t => read ⟨t.val,Nat.lt_trans (item_lt t.property) (eq ▸ p.property)⟩
  | _ => none

def Part.child (p : Part j) (key : String) (read : Part j → Option α) : Option α :=
  (p.field key).bind read

/-- A single-tag object selects its constructor directly. For multiple
    tags replay the constructor priority of the derived archive reader. -/
structure Reader (α : Type) where
  alternatives : List String
  literal : String → Option α
  payload : {j : Json} → (Part j → Option α) → String → Part j → Option α

private def layer (r : Reader α) (j : Json) (read : Part j → Option α) : Option α :=
  let pick := fun tag => (member j tag).bind (r.payload read tag)
  match j with
  | .str key => r.literal key
  | .obj (.node _ .leaf key _ .leaf) => pick key
  | .obj _ => r.alternatives.findSome? pick
  | _ => none

@[specialize] def Reader.decode (r : Reader α) (j : Json) : Option α := layer r j fun child => r.decode child.val
termination_by sizeOf j
decreasing_by exact child.property

def Reader.read (r : Reader α) (j : Json) : Except String α :=
  match r.decode j with
  | some t => .ok t
  | none => .error "no inductive constructor matched"

end Vive.Compiler.Package.TreeCodec
