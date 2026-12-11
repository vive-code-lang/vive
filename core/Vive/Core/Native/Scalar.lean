-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation
import Vive.C.Objects.Labels
import Vive.Core.Native.Floating
import Vive.Core.Native.Integer

/-! Render checked scalar operations and their typed storage paths. -/
namespace Vive.Core.Native

def placeExpression (base : String) (path : PlacePath) (labels : C.Objects.Labels := .indexed) :=
  labels.descend (if path.indirect then "(*" ++ base ++ ")" else base) path.fieldsRev

/-- Scalar C operators preserve raw IEEE transport at every typed boundary. -/
def scalarExpression (place : α → String) (word : β → String) (op : ScalarOp α β)
    (tag : α → String → String := fun _ p => p ++ ".tag")
    (labels : α → C.Objects.Labels := fun _ => .indexed) : String := Id.run do
  let load := fun (p : IEEE.Precision) i => p.cLoad (place i)
  match op with
  | .integer fn a b => return Integer.expression fn (word a) (word b)
  | .copy i => return place i
  | .project i path => return placeExpression (place i) path (labels i)
  | .tag i b => return tag i (placeExpression (place i) ⟨b,[]⟩)
  | .boolSet b => return toString b
  | .boolXor a b => return s!"({place a} != {place b})"
  | .wordOfBool i => return "(uint64_t)" ++ place i
  | .octetOfWord a => return "(uint8_t)(" ++ word a ++ ")"
  | .wordOfOctet i => return "(uint64_t)" ++ place i
  | .fromBits _ a => return word a
  | .ofWord p a => return p.cBits (p.cCast (word a))
  | .bits _ i => return place i
  | .convert p q i => return q.cBits (q.cCast (load p i))
  | .neg p i => return place i ++ " ^ UINT64_C(" ++ toString (2^(p.width-1)) ++ ")"
  | .sqrt p i => return squareRoot p (place i)
  | .binary p fn i j =>
    return p.cBits (load p i ++ " " ++ fn.symbol ++ " " ++ load p j)
  | .fma p i j k =>
    let fn := IEEE.mathSymbol "fma" p ++ "("
    return p.cBits (fn ++ String.intercalate ", " ([i,j,k].map (load p)) ++ ")")

def checkedScalar (place : α → String) (word : β → String) (op : ScalarOp α β)
    (tag : α → String → String := fun _ p => p ++ ".tag")
    (labels : α → C.Objects.Labels := fun _ => .indexed) : String :=
  if op.arithmetic then scalarExpression (orderedValue ∘ place) (orderedValue ∘ word) op tag labels
  else scalarExpression place word op tag labels

end Vive.Core.Native
