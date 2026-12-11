-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Formula
import Vive.IEEE.Ambient.Instruction

/-!
# Ambient formulas and their numeric input frame

The formula boundary distinguishes evaluation in a single C
expression, a private scalar call under the strict ambient policy,
and a private call under the driver's policy. Each input has either
a floating representation or a mathematical integer in its declared
source interval. A group shares these inputs and lists its results
in publication order.
-/

namespace Vive.IEEE.Ambient.Formula

inductive Style where
  | expression
  | strictCall
  | driver
  deriving DecidableEq, Repr

structure Program where
  style : Style
  precision : Precision
  kinds : List InputKind
  terms : List Expression
  results : List FormulaResult

def port : InputKind → Port
  | .fp p => .fp p
  | _ => .word

def resultPort (p : Precision) : FormulaResult → Port
  | .number => .fp p
  | .predicate | .integer => .word

def Program.inputs (p : Program) := p.kinds.map port
def Program.outputs (p : Program) := p.results.map (resultPort p.precision)

def kindOf : IntKind → InputKind
  | .i32 => .i32
  | .u32 => .u32
  | .i64 => .i64
  | .u64 => .u64

inductive Input where
  | number (p : Precision) (v : Raw p)
  | integer (kind : IntKind) (v : Int)
  deriving Repr

def Input.kind : Input → InputKind
  | .number p _ => .fp p
  | .integer k _ => kindOf k

def read (getInt : IntKind → UInt64 → Option Int) (k : InputKind) (w : UInt64) : Option Input :=
  let int := fun kind => (getInt kind w).map (.integer kind)
  match k with
  | .fp p => some (.number p (bits p w))
  | .i32 => int .i32
  | .u32 => int .u32
  | .i64 => int .i64
  | .u64 => int .u64

def extract (getInt : IntKind → UInt64 → Option Int) : List InputKind → List UInt64 → Option (List Input)
  | [], [] => some []
  | ty::types, w::words => do return (← read getInt ty w) :: (← extract getInt types words)
  | _, _ => none

def prepare (p : Program) (ws : List UInt64) := extract IntKind.operand? p.kinds ws

/-- The emitted negative finite literal uses a unary minus on the
    exact nonnegative hexadecimal spelling. -/
def literal (p : Precision) (v : UInt64) : Expression :=
  match decode p (bits p v) with
  | .finite true .. => .neg (.bits (wordBits (negate p (bits p v))))
  | _ => .bits v

def normalized (p : Precision) : Expression → Expression
  | .bits w => literal p w
  | .neg e => .neg (normalized p e)
  | .math1 fn e => .math1 fn (normalized p e)
  | .mathInteger fn e => .mathInteger fn (normalized p e)
  | .mathExponent fn e i => .mathExponent fn (normalized p e) i
  | .math2 fn a b => .math2 fn (normalized p a) (normalized p b)
  | .binary op a b => .binary op (normalized p a) (normalized p b)
  | .compare op a b => .compare op (normalized p a) (normalized p b)
  | .logical op a b => .logical op (normalized p a) (normalized p b)
  | .logicalNot e => .logicalNot (normalized p e)
  | .select op a b y n => .select op (normalized p a) (normalized p b) (normalized p y) (normalized p n)
  | .conditional c y n => .conditional (normalized p c) (normalized p y) (normalized p n)
  | e => e

def Program.normal (p : Program) := {p with terms := p.terms.map (normalized p.precision)}

end Vive.IEEE.Ambient.Formula
