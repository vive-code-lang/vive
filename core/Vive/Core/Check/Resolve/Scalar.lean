-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lanes.Syntax
import Vive.Core.Check.Operands

/-! Resolve floating arithmetic and packed lanes. -/
namespace Vive.Core.Check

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
    | "fp.of_word", [a] => pure (.ofWord p (← d.word a))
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

def floatReads (xs : List Arg) := xs.filterMap fun | .reg i => some i | _ => none

def floatLiterals (xs : List Arg) := xs.filterMap fun
  | .lit n => some (IntLiteral.value n.toNat)
  | _ => none

def floatInput (d : OperandScope) (fn : FloatFn) (name : String) : Result Arg :=
  if fn.wordInput then d.word name else do return .reg (← d.index name)

/-- Conversion and bit extraction can have an open input and a closed result. -/
def openFloating (d : OperandScope) (name dst : String) (args : List String) : Bool :=
  let parameter := fun n => (d.index n).toOption.any fun i => (d.slot i).ty matches .var _
  !d.decl.params.isEmpty && (parameter dst ||
    ((name == "fp.bits" || name == "fp.convert") && args.head?.any parameter))

/-- Preserve the exact operands and the unresolved precision until the
    caller's type arguments are available. -/
def typedFloating (d : OperandScope) (name dst : String) (args : List String) : Result Op := do
  unless openFloating d name dst args do return ← resolveScalar d name dst args
  let some fn := FloatFn.ofName? name | throw s!"unknown scalar instruction '{name}'"
  let i ← d.index dst
  let xs ← args.mapM (floatInput d fn)
  let reads := floatReads xs
  let target := (d.slot i).ty
  let inputs := reads.map fun j => (d.slot j).ty
  let literals := floatLiterals xs
  unless fn.accepts target inputs literals do
    throw s!"'{name}' requires matching floating operands. Convert different precisions explicitly"
  return .openScalar i (.floating fn) reads literals

def resolveLane (scope : OperandScope) (target : String) (op : IR.LaneOp)
    (args : List String) : Result Op := do
  let use ← op.arguments args "0" IR.LaneWidth.parse?
  return .bin (.lanes op use.width) (← scope.typed target .word) (← scope.word use.left) (← scope.word use.right)

end Vive.Core.Check
