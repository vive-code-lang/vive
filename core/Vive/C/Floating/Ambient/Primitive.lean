-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Ambient.Reader

/-!
# The parsed operation of an ambient numeric leaf

Read the emitted function in order, including an optional integer
guard, an ordered computation, its result pointer and the successful
return. The parser recovers the
primitive from C operators, casts and helper symbols. It records the
comparison constants from the guard separately.
-/

namespace Vive.C.Floating.Ambient

open IEEE IEEE.Ambient
open Scalar (Variable)
namespace Reader

def arithmetic (s : String) := (Floating.Parser.operator s).bind floatingOp?

private def conversion (p : Precision) (vs : List Variable) : Read Instruction := do
  guard ((← paren (named Floating.Parser.castType)) = p)
  (do return .convert (← issued (load vs 0)) p) <|>
  (keyword "VV_IEEE_BITS_OPERAND" *> paren do
    let kind ← integerInput
    operand vs 0
    return .fromInt p kind)

private def binary (p : Precision) (vs : List Variable) : Read Instruction := do
  issued (operandAt vs 0 p)
  let fn ← op arithmetic
  issued (operandAt vs 1 p)
  return .binary p fn

private def functionCall (p : Precision) (vs : List Variable) : Read Instruction := do
  let f ← name
  paren do
    issued (operandAt vs 0 p)
    if Floating.Parser.root f = some (p,false) then return .sqrt p
    if f = (if p = .binary32 then "rintf" else "rint") then return .rint p
    guard (Floating.Parser.fused f = some p)
    punct ","
    issued (operandAt vs 1 p)
    punct ","
    issued (operandAt vs 2 p)
    return .fma p

private def floating (vs : List Variable) : Read Instruction := do
  let p ← named Floating.Parser.bitsType
  paren (issued (conversion p vs <|> binary p vs <|> functionCall p vs))

private def comparison (vs : List Variable) : Read Instruction := paren do
  let p ← load vs 0
  let fn ← op Comparison.ofSymbol?
  guard ((← named Floating.Parser.loadType) = p)
  paren (keyword "VV_IEEE_BITS_OPERAND" *> paren (operand vs 1))
  return .compare p fn

private def truncate (vs : List Variable) : Read Instruction := do
  let kind ← integerOutput
  return .truncate (← load vs 0) kind

private def instruction : Read Adapter := do
  let (f,vs) ← parameters
  let some dst := vs.getLast? | failure
  punct "{"
  let test ← guardCheck (operand vs 0) <|> pure .absent
  destination dst
  punct "="
  let instr ← floating vs <|> issued (comparison vs <|> truncate vs)
  punct ";"
  booleanReturn true
  punct "}"
  return ⟨f,vs,test,instr⟩

end Reader

def readAdapter (src : String) : Option Adapter :=
  (Reader.complete Reader.instruction src).filter (fun a => a.signature)

theorem signature_of_read (read : readAdapter src = some a) : a.signature :=
  of_decide_eq_true (Option.filter_eq_some.mp read).2

end Vive.C.Floating.Ambient
