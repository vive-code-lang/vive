-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation
import Vive.IEEE

namespace Vive.Core.Native

private def fpLoad (p : IEEE.Precision) (bits : String) : String :=
  s!"vv_ieee_{p.spelling}({bits})"

private def fpBits (p : IEEE.Precision) (value : String) : String :=
  s!"vv_ieee_bits{p.width}({value})"

private def fpCast (p : IEEE.Precision) (value : String) : String :=
  (if p == .binary32 then "(float)" else "(double)") ++ value

/-- A hexadecimal floating literal represents every finite IEEE value exactly,
    including subnormals and signed zero. Keep special payloads as raw bits. -/
private def fpLiteral (p : IEEE.Precision) (bits : UInt64) : String := Id.run do
  let n := bits.toNat
  let frac := n % 2^p.fractionBits
  let exp := (n / 2^p.fractionBits) % 2^p.exponentBits
  if exp == p.special then return fpLoad p s!"UINT{p.width}_C({bits})"
  let sig := if exp == 0 then frac else frac + 2^p.fractionBits
  let scale := (Int.ofNat (max 1 exp)) - p.bias - Int.ofNat p.fractionBits
  let suffix := if p == .binary32 then "f" else ""
  let value := "0x" ++ String.mk (Nat.toDigits 16 sig) ++ s!"p{scale}{suffix}"
  return if n < 2^(p.width-1) then value else "(-" ++ value ++ ")"

def placeExpression (base : String) (path : PlacePath) : String :=
  path.fieldsRev.foldr (fun field parent => s!"{parent}.f{field}")
    (if path.indirect then "(*" ++ base ++ ")" else base)

/-- Scalar C operators preserve raw IEEE transport at every typed boundary. -/
def scalarExpression (place : α → String) (word : β → String) (op : ScalarOp α β) : String := Id.run do
  let load := fun (p : IEEE.Precision) i => fpLoad p (place i)
  match op with
  | .copy i => return place i
  | .project i path => return placeExpression (place i) path
  | .boolSet b => return toString b
  | .boolXor a b => return s!"({place a} != {place b})"
  | .wordOfBool i => return "(uint64_t)" ++ place i
  | .octetOfWord a => return "(uint8_t)(" ++ word a ++ ")"
  | .wordOfOctet i => return "(uint64_t)" ++ place i
  | .fromBits _ a => return word a
  | .ofWord p a => return fpBits p (fpCast p (word a))
  | .bits _ i => return place i
  | .convert p q i => return fpBits q (fpCast q (load p i))
  | .neg p i => return place i ++ " ^ UINT64_C(" ++ toString (2^(p.width-1)) ++ ")"
  | .sqrt p i =>
    let fn := if p == .binary32 then "sqrtf(" else "sqrt("
    return fpBits p (fn ++ load p i ++ ")")
  | .binary p fn i j =>
    return fpBits p (load p i ++ " " ++ fn.symbol ++ " " ++ load p j)
  | .fma p i j k =>
    let fn := if p == .binary32 then "fmaf(" else "fma("
    return fpBits p (fn ++ String.intercalate ", " ([i,j,k].map (load p)) ++ ")")

private def truncateSigned (p : IEEE.Precision) (wide : Bool) (x : String) : List String × String := Id.run do
  -- The first inadmissible representation in each sign half accounts for
  -- negative fractions which still truncate to the minimum signed value.
  let (negative, positive) := match p, wide with
    | .binary32, false => ("0xcf000001", "0x4f000000")
    | .binary32, true => ("0xdf000001", "0x5f000000")
    | .binary64, false => ("0xc1e0000000200000", "0x41e0000000000000")
    | .binary64, true => ("0xc3e0000000000001", "0x43e0000000000000")
  let sign := if p == .binary32 then "0x80000000" else "0x8000000000000000"
  let cast := if wide then "(uint64_t)(int64_t)" else "(uint64_t)(int64_t)(int32_t)"
  return ([s!"  if ({x} >= UINT64_C({negative}) || ({x} >= UINT64_C({positive}) && {x} < UINT64_C({sign}))) return false;"],
          cast ++ fpLoad p x)

/-- Operands and results are IEEE bit patterns. Check integer conversions before
    executing them; the host's rounding mode and sticky exceptions are observable. -/
def ambientBody (op : AmbientOp) (symbol prototype : String) (operand : Nat → String) : String := Id.run do
  let x := operand 0
  let mut definition := []
  let (checks, expr) := match op with
    | .fromU32 p => ([s!"  if ({x} > UINT32_MAX) return false;"],
        fpBits p (fpCast p s!"(uint32_t){x}"))
    | .fromI32 p => ([s!"  if ({x} > INT32_MAX && {x} < UINT64_C(0xffffffff80000000)) return false;"],
        fpBits p (fpCast p s!"(int32_t)(uint32_t){x}"))
    | .fromU64 p => ([], fpBits p (fpCast p x))
    | .fromI64 p => ([], fpBits p (fpCast p s!"(int64_t){x}"))
    | .convert p q => ([], scalarExpression operand id (.convert p q 0))
    | .binary p fn => ([], scalarExpression operand id (.binary p fn 0 1))
    | .compare p fn => ([], s!"({fpLoad p x} {fn.symbol} {fpLoad p (operand 1)})")
    | .expression p formula =>
      ([], fpBits p (formula.render p (fun i => fpLoad p (operand i)) (fpLiteral p)))
    | .expressionCall p .. =>
      let inputs := List.range op.inputs.length
      ([], fpBits p ((symbol ++ "_fp_expr(") ++
                      String.intercalate ", " (inputs.map fun i => fpLoad p (operand i)) ++ ")"))
    | .fma p => ([], scalarExpression operand id (.fma p 0 1 2))
    | .sqrt p => ([], scalarExpression operand id (.sqrt p 0))
    | .rint p => ([], fpBits p ((if p == IEEE.Precision.binary32 then "rintf(" else "rint(") ++ fpLoad p x ++ ")"))
    | .truncI32 p => truncateSigned p false x
    | .truncI64 p => truncateSigned p true x
  let body := [prototype ++ " {"] ++ checks ++ [s!"  *a{op.inputs.length} = {expr};", "  return true;", "}"]
  if let .expressionCall p formula policy := op then
    -- The scalar ABI gives the native compiler the original FP operands and
    -- keeps the selected expression policy independent of its checked caller.
    let ty := if p == .binary32 then "float" else "double"
    let arg := fun (i : Nat) => s!"x{i}"
    let params := (List.range op.inputs.length).map fun i => ty ++ " " ++ arg i
    let params := if params.isEmpty then "void" else String.intercalate ", " params
    let scope := if policy == .strictCall then "VV_IEEE_CONTRACT_" else "VV_IEEE_NATIVE_"
    definition := [scope ++ "BEGIN", s!"static VV_IEEE_NATIVE_LEAF {ty} {symbol}_fp_expr({params}) " ++ "{",
                   "  return " ++ formula.render p arg (fpLiteral p) ++ ";", "}", scope ++ "END"]
  if op matches .expression .. then
    return String.intercalate "\n" (["VV_IEEE_CONTRACT_BEGIN"] ++ body ++ ["VV_IEEE_CONTRACT_END"])
  return String.intercalate "\n" (definition ++ body)

end Vive.Core.Native
