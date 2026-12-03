-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Ambient.Formula.Expression

/-!
# Input guards and typed argument binding for a formula

Each checked word is tested in its original representation. Native
formulas receive the cast integer or the loaded floating value at
the declared position. The outer Boolean adapter receives the
physical input and result carriers, with writable pointers for
all result positions.
-/

namespace Vive.C.Floating.Ambient.Formula

open IEEE IEEE.Ambient.Formula
open Scalar (Variable)
open Reader

structure Function where
  name : String
  params : List Variable
  guards : List Test
  program : Program

def Function.signature (f : Function) :=
  f.params.map Variable.ty = (f.program.inputs ++ f.program.outputs).map storage ∧
    (f.params.drop f.program.kinds.length).all Variable.pointer

instance : Decidable (Function.signature f) := by unfold Function.signature; infer_instance

def required : InputKind → Test
  | .i32 => .shifted
  | .u32 => .unsigned
  | _ => .absent

def argument? (g : Test) (k : InputKind) (w : UInt64) :=
  if g.rejects w then none else read (fun ty x => some (castInteger ty x)) k w

def arguments : List Test → List InputKind → List UInt64 → Option (List Input)
  | [], [], [] => some []
  | g::gs, k::ks, w::ws => do return (← argument? g k w) :: (← arguments gs ks ws)
  | _, _, _ => none

def Function.prepare (f : Function) := arguments f.guards f.program.kinds

def checks (vs : List Variable) (count : Nat) : Read (List Test) :=
  (List.range count).mapM fun i => guardCheck (operand vs i) <|> pure .absent

def passed (vs : List Variable) (i : Nat) (kind : InputKind) : Read Unit := do
  match kind with
  | .fp p => operandAt vs i p
  | _ =>
    let actual ← integerInput
    guard (kind == kindOf actual)
    operand vs i

def encoded (p : Precision) (result : FormulaResult) (payload : Read α) : Read α := do
  if result == .number then guard ((← named Floating.Parser.bitsType) = p) else cast "uint64_t"
  paren payload

def assignment (params : List Variable) (i : Nat) (payload : Read α) : Read α := do
  let some dst := params[i]? | failure
  destination dst
  punct "="
  let value ← payload
  punct ";"
  return value

def finish : Read Unit := do
  booleanReturn true
  punct "}"

end Vive.C.Floating.Ambient.Formula
