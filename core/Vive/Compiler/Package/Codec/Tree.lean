-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.JsonInput.Tree

/-! Recursive package values. Child readers have a smaller input,
    so type, layout and instruction trees decode by well-founded recursion. -/
namespace Vive.Compiler.Package.TreeCodec
open Lean

def object (name : String) (fields : List (String × Json)) := Json.mkObj [(name,Json.mkObj fields)]

export Vive.JsonInput (Part)

/-- A single-tag object selects its constructor directly. For multiple
    tags replay the constructor priority of the derived archive reader. -/
structure Reader (α : Type) where
  alternatives : List String
  literal : String → Option α
  payload : {j : Json} → (Part j → Option α) → String → Part j → Option α

private def layer (r : Reader α) (j : Json) (read : Part j → Option α) : Option α :=
  let pick := fun tag => (JsonInput.member j tag).bind (r.payload read tag)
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
