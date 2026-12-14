-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lanes.Syntax
import Vive.Core.Check.Operands

/-! Resolve floating arithmetic and packed lanes. -/
namespace Vive.Core.Check

def numericOperand (s : OperandScope) (text : String) : Result Arg := do
  if let some n ← wordLiteral? text then return .lit n
  return .reg (← s.index text)

def floatInteger (s : OperandScope) (text : String) : Result (Arg × IntRep) := do
  let arg ← numericOperand s text
  let ty := match arg with | .lit _ => Ty.word | .reg i => (s.slot i).ty
  let some d := ty.intDomain? | throw s!"expected an integer, found {ty.spelling}"
  return (arg,d.rep)

def resolveScalar (d : OperandScope) (fn : FloatFn) (i : Nat) (name : String) (args : List String) : Result Op := do
  if fn == .bits then
    let [a] := args | throw "fp.bits expects one floating operand"
    let (j,p) ← d.float a
    expectTy (d.slot i) .word
    return .scalar i (.bits p j)
  let .fp p := (d.slot i).ty | throw s!"'{(d.slot i).name}' must have type f32 or f64"
  let r := fun n => d.typed n (.fp p)
  let instr ← match fn, args with
    | .fromBits, [a] => pure (.fromBits p (← d.word a))
    | .fromBits, [a,b] => do
      let narrow ← d.word a
      let wide ← d.word b
      pure (.fromBits p (if p == .binary32 then narrow else wide))
    | .ofInt, [a] => do
      let (x,r) ← floatInteger d a
      pure (.ofInt p r x)
    | .convert, [a] => do
      let (j,q) ← d.float a
      pure (if p == q then .copy j else .convert q p j)
    | .neg, [a] => pure (.neg p (← r a))
    | .sqrt, [a] => pure (.sqrt p (← r a))
    | .add, [a,b] => pure (.binary p .add (← r a) (← r b))
    | .sub, [a,b] => pure (.binary p .sub (← r a) (← r b))
    | .mul, [a,b] => pure (.binary p .mul (← r a) (← r b))
    | .div, [a,b] => pure (.binary p .div (← r a) (← r b))
    | .fma, [a,b,c] => pure (.fma p (← r a) (← r b) (← r c))
    | _, _ => throw s!"unknown or malformed scalar instruction '{name}'"
  return .scalar i instr

def floatArg : Arg → OpenArg Nat
  | .reg i => .reg i
  | .lit n => .value n.toNat

def floatInput (d : OperandScope) (fn : FloatFn) (name : String) : Result Arg :=
  if fn.takesLiteral then
    if fn == .ofInt then numericOperand d name else d.word name
  else do return .reg (← d.index name)

/-- Conversion and bit extraction can have an open input and a closed result. -/
def openFloating (d : OperandScope) (fn : FloatFn) (i : Nat) (args : List String) : Bool :=
  let parameter := fun i => (d.slot i).ty matches .var _
  !d.decl.params.isEmpty && (parameter i || args.head?.any fun n =>
    (floatInput d fn n).toOption.any fun a => (floatArg a).reg?.any parameter)

/-- Preserve the exact operands and the unresolved precision until the
    caller's type arguments are available. -/
def typedFloating (d : OperandScope) (name dst : String) (args : List String) : Result Op := do
  let some fn := FloatFn.ofName? name | throw s!"unknown or malformed scalar instruction '{name}'"
  let i ← d.index dst
  unless openFloating d fn i args do return ← resolveScalar d fn i name args
  let xs ← args.mapM (floatInput d fn)
  let inputs := xs.map floatArg
  unless fn.accepts (d.slot i).ty (inputs.map (OpenArg.map fun j => (d.slot j).ty)) do
    throw s!"'{name}' requires matching floating operands. Convert different precisions explicitly"
  return .openScalar i (.floating fn) inputs

def resolveLane (scope : OperandScope) (target : String) (op : IR.LaneOp)
    (args : List String) : Result Op := do
  let use ← op.arguments args "0" IR.LaneWidth.parse?
  return .bin (.lanes op use.width) (← scope.typed target .word) (← scope.word use.left) (← scope.word use.right)

end Vive.Core.Check
