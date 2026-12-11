-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.AmbientSignature
import Vive.IEEE.Formula.Render
import Vive.Core.IR.Operation
import Vive.C.Objects.Labels
import Vive.Core.Native.Integer
import Vive.IEEE.Truncation

namespace Vive.Core.Native

private def fpLoad (p : IEEE.Precision) (bits : String) : String :=
  s!"vv_ieee_{p.spelling}({bits})"

private def fpBits (p : IEEE.Precision) (value : String) : String :=
  s!"vv_ieee_bits{p.width}({value})"

private def fpCast (p : IEEE.Precision) (value : String) : String :=
  (if p == .binary32 then "(float)" else "(double)") ++ value

/-- A hexadecimal floating literal represents every finite IEEE value exactly,
    including subnormals and signed zero. Keep special payloads as raw bits. -/
def fpLiteral (p : IEEE.Precision) (bits : UInt64) : String := Id.run do
  let n := bits.toNat
  let frac := n % 2^p.fractionBits
  let exp := (n / 2^p.fractionBits) % 2^p.exponentBits
  if exp == p.special then return fpLoad p s!"UINT{p.width}_C({bits})"
  let sig := if exp == 0 then frac else frac + 2^p.fractionBits
  let scale := (Int.ofNat (max 1 exp)) - p.bias - Int.ofNat p.fractionBits
  let suffix := if p == .binary32 then "f" else ""
  let value := "0x" ++ String.mk (Nat.toDigits 16 sig) ++ s!"p{scale}{suffix}"
  return if n < 2^(p.width-1) then value else "(-" ++ value ++ ")"

def placeExpression (base : String) (path : PlacePath) (labels : C.Objects.Labels := .indexed) :=
  labels.descend (if path.indirect then "(*" ++ base ++ ")" else base) path.fieldsRev

def squareRoot (p : IEEE.Precision) (raw : String) (inDomain := false) : String :=
  let root := if inDomain then "VV_IEEE_DOMAIN_SQRT" else "VV_IEEE_SQRT"
  fpBits p s!"{root}{p.width}({fpLoad p raw})"

/-- Scalar C operators preserve raw IEEE transport at every typed boundary. -/
def scalarExpression (place : α → String) (word : β → String) (op : ScalarOp α β)
    (tag : α → String → String := fun _ p => p ++ ".tag")
    (labels : α → C.Objects.Labels := fun _ => .indexed) : String := Id.run do
  let load := fun (p : IEEE.Precision) i => fpLoad p (place i)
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
  | .ofWord p a => return fpBits p (fpCast p (word a))
  | .bits _ i => return place i
  | .convert p q i => return fpBits q (fpCast q (load p i))
  | .neg p i => return place i ++ " ^ UINT64_C(" ++ toString (2^(p.width-1)) ++ ")"
  | .sqrt p i => return squareRoot p (place i)
  | .binary p fn i j =>
    return fpBits p (load p i ++ " " ++ fn.symbol ++ " " ++ load p j)
  | .fma p i j k =>
    let fn := if p == .binary32 then "fmaf(" else "fma("
    return fpBits p (fn ++ String.intercalate ", " ([i,j,k].map (load p)) ++ ")")

def orderedValue (x : String) := s!"VV_IEEE_EVAL({x})"

def checkedResult (admitted : Bool) (x : String) (word := false) :=
  let order := if admitted then "VV_IEEE_EVAL" else "VV_IEEE_TRAPPING"
  let suffix := if word then "_WORD" else ""
  s!"{order}{suffix}({x})"

def checkedScalar (place : α → String) (word : β → String) (op : ScalarOp α β)
    (tag : α → String → String := fun _ p => p ++ ".tag")
    (labels : α → C.Objects.Labels := fun _ => .indexed) : String :=
  if op.arithmetic then scalarExpression (orderedValue ∘ place) (orderedValue ∘ word) op tag labels
  else scalarExpression place word op tag labels

private inductive Truncation where | i32 | i64 | u32 | u64

/-- Test representations so refusal cannot disturb the exception flags. The
    negative bound includes fractions whose integer part is still in range. -/
private def truncateInteger (p : IEEE.Precision) (target : Truncation) (x : String) :
    List String × String := Id.run do
  let (signed, magnitudeBits, cast) := match target with
    | .i32 => (true, 31, "(uint64_t)(int64_t)(int32_t)")
    | .i64 => (true, 63, "(uint64_t)(int64_t)")
    | .u32 => (false, 32, "(uint64_t)(uint32_t)")
    | .u64 => (false, 64, "(uint64_t)")
  let sign := 2^(p.width - 1)
  let positive := p.integerLimit magnitudeBits
  let negative := sign + (if signed then positive + 2^(p.fractionBits - magnitudeBits) else p.integerLimit 0)
  return ([s!"  if ({x} >= UINT64_C({negative}) || ({x} >= UINT64_C({positive}) && {x} < UINT64_C({sign}))) return false;"],
          cast ++ fpLoad p (orderedValue x))

private def formulaCType (p : IEEE.Precision) : IEEE.FormulaResult → String
  | .number => (IEEE.InputKind.fp p).cType
  | .predicate => "bool"
  | .integer => "uint64_t"

private def formulaBits (p : IEEE.Precision) (kind : IEEE.FormulaResult) (value : String) : String :=
  if kind == .number then fpBits p value else "(uint64_t)(" ++ value ++ ")"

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

/-- A Core word carries unsigned integers directly and signed integers sign-extended to 64 bits. -/
def nativeWordOperand (kind : IEEE.InputKind) (v : String) : String :=
  match kind with
  | .u32 => s!"(uint32_t){v}"
  | .i32 => s!"(int32_t)(uint32_t){v}"
  | .i64 => s!"(int64_t){v}"
  | .u64 | .fp _ => v

/-- Shift the canonical i32 interval to [0, UINT32_MAX] in word arithmetic. -/
def signed32Offset (v : String) := "(" ++ v ++ " + UINT64_C(0x80000000))"

private def invalidNativeWord? (kind : IEEE.InputKind) (v : String) : Option String :=
  match kind with
  | .u32 => some s!"{v} > UINT32_MAX"
  | .i32 => some s!"{signed32Offset v} > UINT32_MAX"
  | _ => none

/-- Operands and results are IEEE bit patterns. Check integer conversions before
    executing them; the host's rounding mode and sticky exceptions are observable. -/
def ambientBody (admitted : Bool) (op : AmbientOp) (symbol prototype : String) (operand : Nat → String) : Result String := do
  let raw := operand
  let operand := match op with
    | .expressionCall .. | .expressionGroup .. => raw
    | _ => orderedValue ∘ raw
  let x := operand 0
  let kinds ← op.argumentKinds
  let input := fun i => match kinds[i]! with
    | .fp p => fpLoad p (operand i)
    | kind => nativeWordOperand kind (operand i)
  let mut guards := []
  for i in [:kinds.size] do
    if let some invalid := invalidNativeWord? kinds[i]! (raw i) then
      guards := s!"  if ({invalid}) return false;" :: guards
  let word := (← op.outputs) matches [.word]
  let emit := fun (checks : List String) (expr : String) =>
    let body := [prototype ++ " {"] ++ guards.reverse ++ checks ++
      [s!"  *a{kinds.size} = {checkedResult admitted expr word};", "  return true;", "}"]
    if op matches .expression .. then
      String.intercalate "\n" (["VV_IEEE_CONTRACT_BEGIN"] ++ body ++ ["VV_IEEE_CONTRACT_END"])
    else String.intercalate "\n" body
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
    return emit [] (fpBits p (fpCast p s!"VV_IEEE_INTEGER_OPERAND({arg})"))
  | .convert p q => return emit [] (scalarExpression operand id (.convert p q 0))
  | .binary p fn => return emit [] (scalarExpression operand id (.binary p fn 0 1))
  | .compare p fn => return emit [] s!"({fpLoad p x} {fn.symbol} {fpLoad p (operand 1)})"
  | .expression p formula =>
    -- A comparison and its selected arm can use the same floating operand.
    -- Bind the inputs once without hoisting any arithmetic out of an arm.
    let name := fun (i : Nat) => s!"x{i}"
    let inputs := kinds.toList.zipIdx.map fun (kind,i) =>
      s!"  const {kind.cType} {name i} = {input i};"
    return emit inputs (formulaBits p (← formula.resultType) (formula.render p name (orderedValue ∘ fpLiteral p)))
  | .fma p => return emit [] (scalarExpression operand id (.fma p 0 1 2))
  | .sqrt p => return emit [] (scalarExpression operand id (.sqrt p 0))
  | .rint p =>
    let fn := if p == .binary32 then "rintf(" else "rint("
    return emit [] (fpBits p (fn ++ fpLoad p x ++ ")"))
  | .truncI32 p => return truncate p .i32
  | .truncI64 p => return truncate p .i64
  | .truncU32 p => return truncate p .u32
  | .truncU64 p => return truncate p .u64

end Vive.Core.Native
