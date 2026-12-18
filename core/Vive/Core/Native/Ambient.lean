-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.AmbientSignature
import Vive.IEEE.Formula.Render
import Vive.Core.Native.Scalar
import Vive.C.Floating.Ambient.Guard

/-! C adapters for ambient operations and grouped floating formulas. -/
namespace Vive.Core.Native

/-- Refuse from the input bits before touching the floating environment.
    The same unsigned interval is checked by the C adapter reader. -/
private def truncateInteger (p : IEEE.Precision) (target : IEEE.Ambient.IntKind) (x : String) :
    List String × String :=
  let cast := match target with
    | .i32 => "(uint64_t)(int64_t)(int32_t)"
    | .i64 => "(uint64_t)(int64_t)"
    | .u32 => "(uint64_t)(uint32_t)"
    | .u64 => "(uint64_t)"
  let bounds := C.Floating.Ambient.interval p target
  ([s!"  if ({x} >= UINT64_C({bounds.negative}) || ({x} >= UINT64_C({bounds.positive}) && {x} < UINT64_C({bounds.sign}))) return false;"],
   cast ++ p.cLoad (orderedValue x))

private def formulaCType (p : IEEE.Precision) : IEEE.FormulaResult → String
  | .number => p.cType
  | .predicate => "bool"
  | .integer => "uint64_t"

private def formulaBits (p : IEEE.Precision) (kind : IEEE.FormulaResult) (value : String) : String :=
  if kind == .number then p.cBits value else "(uint64_t)(" ++ value ++ ")"

/-- Each native expression runs at the scalar ABI of its inputs. Grouped
    results share a call, so a driver can select paired math-library routines. -/
private def expressionCallBody (admitted : Bool) (p : IEEE.Precision) (first : IEEE.Expression)
    (rest : List IEEE.Expression) (policy : ExpressionPolicy) (symbol prototype : String)
    (kinds : Array IEEE.InputKind) (input : Nat → String) (guards : List String) : Result String := do
  let firstType ← first.resultType
  let arg := fun (i : Nat) => s!"x{i}"
  let params := kinds.toList.zipIdx.map fun (kind,i) => kind.cType ++ " " ++ arg i
  let params := if params.isEmpty then "void" else String.intercalate ", " params
  let scope := if policy == .strictCall then "VV_IEEE_CONTRACT_" else "VV_IEEE_NATIVE_"
  let call := symbol ++ "_fp_expr(" ++ String.intercalate ", " ((List.range kinds.size).map input) ++ ")"
  let literal := if policy == .strictCall then orderedValue ∘ fpLiteral p else fpLiteral p
  let render := fun (e : IEEE.Expression) => e.render p arg literal
  let resultTypes := firstType :: (← rest.mapM IEEE.Expression.resultType)
  let (resultType, fields, evaluate, publish) := if rest.isEmpty then
    let bits := formulaBits p firstType call
    let value := if !admitted && policy == .strictCall then checkedResult false bits (firstType != .number) else bits
    (formulaCType p firstType, [], ["  return " ++ render first ++ ";"],
     [s!"  *a{kinds.size} = {value};"])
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

private def invalidNativeWord? (kind : IEEE.InputKind) (v : String) : Option String :=
  match kind with
  | .u32 => some s!"{v} > UINT32_MAX"
  | .i32 => some s!"{signed32Offset v} > UINT32_MAX"
  | _ => none

/-- Operands and results are IEEE bit patterns. Check integer conversions before
    executing them because the host's rounding mode and sticky exceptions are observable. -/
def ambientBody (admitted : Bool) (op : AmbientOp) (symbol prototype : String) (operand : Nat → String) : Result String := do
  let raw := operand
  let operand := match op with
    | .expressionCall .. | .expressionGroup .. => raw
    | _ => orderedValue ∘ raw
  let x := operand 0
  let kinds ← op.argumentKinds
  let input := fun i => match kinds[i]! with
    | .fp p => p.cLoad (operand i)
    | kind => nativeWordOperand kind (operand i)
  let mut guards := []
  for i in [:kinds.size] do
    if let some invalid := invalidNativeWord? kinds[i]! (raw i) then
      guards := s!"  if ({invalid}) return false;" :: guards
  let word := (← op.outputs) matches [.word]
  let publish := fun (checks : List String) (result : String) =>
    let body := [prototype ++ " {"] ++ guards.reverse ++ checks ++
      [s!"  *a{kinds.size} = {result};", "  return true;", "}"]
    if op matches .expression .. then
      String.intercalate "\n" (["VV_IEEE_CONTRACT_BEGIN"] ++ body ++ ["VV_IEEE_CONTRACT_END"])
    else String.intercalate "\n" body
  let emit := fun checks expr => publish checks (checkedResult admitted expr word)
  let arithmetic := fun (op : ScalarOp Nat String) =>
    publish [] (scalarExpression raw id op (admitted := some admitted))
  let floating := fun (p : IEEE.Precision) expr => publish [] (p.cBits (checkedResult admitted expr))
  let truncate := fun p target =>
    let (checks, expr) := truncateInteger p target (raw 0)
    emit checks expr
  match op with
  | .expressionCall p formula policy =>
    expressionCallBody admitted p formula [] policy symbol prototype kinds input guards.reverse
  | .expressionGroup p first second rest =>
    expressionCallBody admitted p first (second :: rest) .nativeCall symbol prototype kinds input guards.reverse
  | .fromBinary16Bits _ | .toBinary16Bits _ =>
    let widen := op matches .fromBinary16Bits _
    let checks := if widen then [s!"  if ({raw 0} > UINT16_MAX) return false;"] else []
    let expr := if widen then s!"vv_ieee_bits32((float)vv_ieee_f16({x}))"
                else s!"vv_ieee_bits16((_Float16)vv_ieee_f32({x}))"
    return String.intercalate "\n" ([prototype ++ " {", "#if VV_IEEE_HAS_BINARY16"] ++ checks ++
      [s!"  *a1 = {checkedResult (admitted || op.driverInline) expr word};", "  return true;", "#else", "  (void)a0; (void)a1; return false;", "#endif", "}"])
  | .fromU32 p | .fromI32 p | .fromU64 p | .fromI64 p =>
    let arg := nativeWordOperand kinds[0]! (raw 0)
    return floating p (p.cCast (orderedBits arg))
  | .convert p q => return arithmetic (.convert p q 0)
  | .binary p fn => return arithmetic (.binary p fn 0 1)
  | .compare p fn => return emit [] s!"({p.cLoad x} {fn.symbol} {p.cLoad (orderedBits (raw 1))})"
  | .expression p formula =>
    -- A comparison and its selected arm can use the same floating operand.
    -- Bind the inputs once without hoisting any arithmetic out of an arm.
    let name := fun (i : Nat) => s!"x{i}"
    let inputs := kinds.toList.zipIdx.map fun (kind,i) =>
      s!"  const {kind.cType} {name i} = {input i};"
    return emit inputs (formulaBits p (← formula.resultType) (formula.render p name (orderedValue ∘ fpLiteral p)))
  | .fma p => return arithmetic (.fma p 0 1 2)
  | .sqrt p => return arithmetic (.sqrt p 0)
  | .rint p =>
    let fn := IEEE.mathSymbol "rint" p ++ "("
    return floating p (fn ++ orderedValue (p.cLoad (raw 0)) ++ ")")
  | .truncI32 p => return truncate p .i32
  | .truncI64 p => return truncate p .i64
  | .truncU32 p => return truncate p .u32
  | .truncU64 p => return truncate p .u64

end Vive.Core.Native
