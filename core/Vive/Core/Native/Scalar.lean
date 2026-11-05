-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation
import Vive.IEEE

namespace Vive.Core.Native

def placeExpression (base : String) (path : PlacePath) : String :=
  path.fieldsRev.foldr (fun field parent => s!"{parent}.f{field}")
    (if path.indirect then "(*" ++ base ++ ")" else base)

/-- Scalar C operators preserve raw IEEE transport at every typed boundary. -/
def scalarExpression (place : α → String) (word : β → String) (op : ScalarOp α β) : String := Id.run do
  let load := fun (p : IEEE.Precision) i => "vv_ieee_" ++ p.spelling ++ "(" ++ place i ++ ")"
  let bits := fun (p : IEEE.Precision) value =>
    "vv_ieee_bits" ++ toString p.width ++ "(" ++ value ++ ")"
  let cast := fun (p : IEEE.Precision) value => (if p == .binary32 then "(float)" else "(double)") ++ value
  match op with
  | .copy i => return place i
  | .project i path => return placeExpression (place i) path
  | .boolSet b => return toString b
  | .boolXor a b => return s!"({place a} != {place b})"
  | .wordOfBool i => return "(uint64_t)" ++ place i
  | .octetOfWord a => return "(uint8_t)(" ++ word a ++ ")"
  | .wordOfOctet i => return "(uint64_t)" ++ place i
  | .readOctet i => return "*" ++ place i
  | .fromBits _ a => return word a
  | .ofWord p a => return bits p (cast p (word a))
  | .bits _ i => return place i
  | .convert p q i => return bits q (cast q (load p i))
  | .neg p i => return place i ++ " ^ UINT64_C(" ++ toString (2^(p.width-1)) ++ ")"
  | .sqrt p i =>
    let fn := if p == .binary32 then "sqrtf(" else "sqrt("
    return bits p (fn ++ load p i ++ ")")
  | .binary p fn i j =>
    let token := match fn with | .add => " + " | .sub => " - " | .mul => " * " | .div => " / "
    return bits p (load p i ++ token ++ load p j)
  | .fma p i j k =>
    let fn := if p == .binary32 then "fmaf(" else "fma("
    return bits p (fn ++ String.intercalate ", " ([i,j,k].map (load p)) ++ ")")

/-- Operands and results are IEEE bit patterns. Check integer conversions before
    executing them; the host's rounding mode and sticky exceptions are observable. -/
def ambientBody (op : AmbientF32) (prototype : String) (operand : Nat → String) : String := Id.run do
  let x := operand 0
  let (checks, result, expr) := match op with
    | .fromU32 => ([s!"  if ({x} > UINT32_MAX) return false;"], "a1",
        s!"vv_ieee_bits32((float)(uint32_t){x})")
    | .binary op => ([], "a2", scalarExpression operand id (.binary .binary32 op 0 1))
    | .truncI32 => ([s!"  if ({x} > UINT32_C(0xcf000000) || ({x} >= UINT32_C(0x4f000000) && {x} < UINT32_C(0x80000000))) return false;"], "a1",
        s!"(uint64_t)(int64_t)(int32_t)vv_ieee_f32({x})")
  return String.intercalate "\n" ([prototype ++ " {"] ++ checks ++ [s!"  *{result} = {expr};", "  return true;", "}"])

end Vive.Core.Native
