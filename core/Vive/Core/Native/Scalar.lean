-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation
import Vive.C.Objects.Labels
import Vive.Core.Native.Floating
import Vive.Core.Native.Integer
import Vive.Core.Truncation
import Vive.C.Word

/-! Render checked scalar operations and their typed storage paths. -/
namespace Vive.Core.Native

def truncation : Truncation.Words String String where
  lit w := s!"UINT64_C({w})"
  bin f a b := "(" ++ C.binary f a b ++ ")"
  cmp f a b := "(" ++ C.compare f a b ++ ")"
  either a b := s!"({a} || {b})"
  andNot a b := s!"(!{b} && {a})"
  select c x y := s!"({c} ? {x} : {y})"

def floatWord (x : String) := "((uint64_t)(" ++ x ++ "))"

def placeExpression (base : String) (path : PlacePath) (labels : C.Objects.Labels := .indexed) :=
  labels.descend (if path.indirect then "(*" ++ base ++ ")" else base) path.fieldsRev

/-- The frame stores bits. Order a strict operation on its floating inputs and
    result, keeping the bit casts outside the operation. Lane maps have their
    own effect policy and leave `admitted` unset. -/
def scalarExpression (place : α → String) (word : β → String) (op : ScalarOp α β)
    (tag : α → String → String := fun _ p => p ++ ".tag")
    (labels : α → C.Objects.Labels := fun _ => .indexed)
    (admitted : Option Bool := none) (rootInDomain := false) : String := Id.run do
  let load := fun (p : IEEE.Precision) i =>
    let x := p.cLoad (place i)
    if admitted.isSome then orderedValue x else x
  let bits := fun (p : IEEE.Precision) x =>
    p.cBits (match admitted with | some policy => checkedResult policy x | none => x)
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
  | .ofInt p r a =>
    let x := Integer.cast r (word a)
    return bits p (p.cCast (if admitted.isSome then orderedBits x else x))
  | .toInt p d i => return truncation.value p (floatWord (place i)) d
  | .bits _ i => return place i
  | .convert p q i => return bits q (q.cCast (load p i))
  | .neg p i => return place i ++ " ^ UINT64_C(" ++ toString (2^(p.width-1)) ++ ")"
  | .sqrt p i =>
    let root := if rootInDomain then "VV_IEEE_DOMAIN_SQRT" else "VV_IEEE_SQRT"
    return bits p s!"{root}{p.width}({load p i})"
  | .binary p fn i j =>
    return bits p (load p i ++ " " ++ fn.symbol ++ " " ++ load p j)
  | .fma p i j k =>
    let fn := IEEE.mathSymbol "fma" p ++ "("
    return bits p (fn ++ String.intercalate ", " ([i,j,k].map (load p)) ++ ")")

end Vive.Core.Native
