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

private def formulaCType (p : IEEE.Precision) : IEEE.FormulaResult → String
  | .number => (IEEE.InputKind.fp p).cType
  | .predicate => "bool"

private def formulaBits (p : IEEE.Precision) (kind : IEEE.FormulaResult) (value : String) : String :=
  if kind == .predicate then "(uint64_t)(" ++ value ++ ")" else fpBits p value

/-- Each native expression runs at the scalar ABI of its inputs. Grouped
    results share a call, so a driver can select paired math-library routines. -/
private def expressionCallBody (p : IEEE.Precision) (first : IEEE.Expression)
    (rest : List IEEE.Expression) (policy : ExpressionPolicy) (symbol prototype : String)
    (kinds : Array IEEE.InputKind) (input : Nat → String) (guards : List String) : Result String := do
  let firstType ← first.resultType
  let arg := fun (i : Nat) => s!"x{i}"
  let params := kinds.toList.zipIdx.map fun (kind,i) => kind.cType ++ " " ++ arg i
  let params := if params.isEmpty then "void" else String.intercalate ", " params
  let scope := if policy == .strictCall then "VV_IEEE_CONTRACT_" else "VV_IEEE_NATIVE_"
  let call := symbol ++ "_fp_expr(" ++ String.intercalate ", " ((List.range kinds.size).map input) ++ ")"
  let render := fun (e : IEEE.Expression) => e.render p arg (fpLiteral p)
  let resultTypes := firstType :: (← rest.mapM IEEE.Expression.resultType)
  let (resultType, fields, evaluate, publish) := if rest.isEmpty then
    (formulaCType p firstType, [], ["  return " ++ render first ++ ";"],
     [s!"  *a{kinds.size} = {formulaBits p firstType call};"])
  else Id.run do
    let aggregate := "struct " ++ symbol ++ "_fp_results"
    let formulas := (first :: rest).zipIdx
    let members := resultTypes.zipIdx.map fun (kind,i) => s!"  {formulaCType p kind} r{i};"
    let fill := formulas.map fun (e,i) => s!"  values.r{i} = {render e};"
    let outputs := resultTypes.zipIdx.map fun (kind,i) =>
      s!"  *a{kinds.size+i} = {formulaBits p kind s!"values.r{i}"};"
    return (aggregate, [aggregate ++ " {"] ++ members ++ ["};"],
            [s!"  {aggregate} values;"] ++ fill ++ ["  return values;"],
            [s!"  const {aggregate} values = {call};"] ++ outputs)
  return String.intercalate "\n" ([scope ++ "BEGIN"] ++ fields ++
    [s!"static VV_IEEE_NATIVE_LEAF {resultType} {symbol}_fp_expr({params}) " ++ "{"] ++ evaluate ++
    ["}", scope ++ "END", prototype ++ " {"] ++ guards ++ publish ++ ["  return true;", "}"])

/-- Operands and results are IEEE bit patterns. Check integer conversions before
    executing them; the host's rounding mode and sticky exceptions are observable. -/
def ambientBody (op : AmbientOp) (symbol prototype : String) (operand : Nat → String) : Result String := do
  let x := operand 0
  let kinds ← op.argumentKinds
  let input := fun i => match kinds[i]! with
    | .fp p => fpLoad p (operand i)
    | .u32 => s!"(uint32_t){operand i}"
    | .i32 => s!"(int32_t)(uint32_t){operand i}"
    | .u64 => operand i
    | .i64 => s!"(int64_t){operand i}"
  let mut guards := []
  for i in [:kinds.size] do
    let v := operand i
    match kinds[i]! with
    | .u32 => guards := s!"  if ({v} > UINT32_MAX) return false;" :: guards
    | .i32 => guards := s!"  if ({v} > INT32_MAX && {v} < UINT64_C(0xffffffff80000000)) return false;" :: guards
    | _ => pure ()
  let emit := fun (checks : List String) (expr : String) =>
    let body := [prototype ++ " {"] ++ guards.reverse ++ checks ++
      [s!"  *a{kinds.size} = {expr};", "  return true;", "}"]
    if op matches .expression .. then
      String.intercalate "\n" (["VV_IEEE_CONTRACT_BEGIN"] ++ body ++ ["VV_IEEE_CONTRACT_END"])
    else String.intercalate "\n" body
  match op with
  | .expressionCall p formula policy =>
    expressionCallBody p formula [] policy symbol prototype kinds input guards.reverse
  | .expressionGroup p first second rest =>
    expressionCallBody p first (second :: rest) .nativeCall symbol prototype kinds input guards.reverse
  | .fromU32 p | .fromI32 p | .fromU64 p | .fromI64 p =>
    return emit [] (fpBits p (fpCast p (input 0)))
  | .convert p q => return emit [] (scalarExpression operand id (.convert p q 0))
  | .binary p fn => return emit [] (scalarExpression operand id (.binary p fn 0 1))
  | .compare p fn => return emit [] s!"({fpLoad p x} {fn.symbol} {fpLoad p (operand 1)})"
  | .expression p formula => return emit [] (formulaBits p (← formula.resultType) (formula.render p input (fpLiteral p)))
  | .fma p => return emit [] (scalarExpression operand id (.fma p 0 1 2))
  | .sqrt p => return emit [] (scalarExpression operand id (.sqrt p 0))
  | .rint p =>
    let fn := if p == .binary32 then "rintf(" else "rint("
    return emit [] (fpBits p (fn ++ fpLoad p x ++ ")"))
  | .truncI32 p | .truncI64 p =>
    let (checks,expr) := truncateSigned p (op matches .truncI64 _) x
    return emit checks expr

end Vive.Core.Native
