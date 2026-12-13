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

def resolveScalar (d : OperandScope) (name dst : String) (args : List String) : Result Op := do
  if name == "fp.bits" then
    let [a] := args | throw "fp.bits expects one floating operand"
    let (i,p) ← d.float a
    return .scalar (← d.typed dst .word) (.bits p i)
  let (i,p) ← d.float dst
  let r := fun n => d.typed n (.fp p)
  let instr ← match name, args with
    | "fp.from_bits", [a] => pure (.fromBits p (← d.word a))
    | "fp.from_bits", [a,b] => do
      let narrow ← d.word a
      let wide ← d.word b
      pure (.fromBits p (if p == .binary32 then narrow else wide))
    | "fp.of_word", [a] => do
      let (x,r) ← floatInteger d a
      pure (.ofInt p r x)
    | "fp.convert", [a] => do
      let (j,q) ← d.float a
      pure (if p == q then .copy j else .convert q p j)
    | "fp.neg", [a] => pure (.neg p (← r a))
    | "fp.sqrt", [a] => pure (.sqrt p (← r a))
    | "fp.add", [a,b] => pure (.binary p .add (← r a) (← r b))
    | "fp.sub", [a,b] => pure (.binary p .sub (← r a) (← r b))
    | "fp.mul", [a,b] => pure (.binary p .mul (← r a) (← r b))
    | "fp.div", [a,b] => pure (.binary p .div (← r a) (← r b))
    | "fp.fma", [a,b,c] => pure (.fma p (← r a) (← r b) (← r c))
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
def openFloating (d : OperandScope) (name dst : String) (args : List String) : Bool :=
  let parameter := fun i => (d.slot i).ty matches .var _
  !d.decl.params.isEmpty && ((d.index dst).toOption.any parameter ||
    (FloatFn.ofName? name).any fun fn => args.head?.any fun n =>
      (floatInput d fn n).toOption.any fun a => (floatArg a).reg?.any parameter)

/-- Preserve the exact operands and the unresolved precision until the
    caller's type arguments are available. -/
def typedFloating (d : OperandScope) (name dst : String) (args : List String) : Result Op := do
  unless openFloating d name dst args do return ← resolveScalar d name dst args
  let some fn := FloatFn.ofName? name | throw s!"unknown scalar instruction '{name}'"
  let i ← d.index dst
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
