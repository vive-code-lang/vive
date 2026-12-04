-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Ambient.Formula.Adapter

/-!
# Reading one ambient expression inside its Boolean worker

All input guards precede the local scalar bindings. A single
parenthesized formula computes the assigned result. The scope
markers select contraction under the enclosing rounding policy.
The final observation binds to precisely the output pointer.
-/

namespace Vive.C.Floating.Ambient.Formula

open IEEE IEEE.Ambient.Formula
open Scalar (Variable)
open Reader

private def localInput (vs : List Variable) (i : Nat) : Read InputKind := do
  keyword "const"
  let k ← named inputKind
  keyword (inputName i)
  punct "="
  passed vs i k
  punct ";"
  return k

private def inlineValue (p : Precision) (inputs : List InputKind) : Read (FormulaResult × Expression) := do
  let isNumber ← (do guard ((← named Floating.Parser.bitsType) = p); pure true) <|>
    (do cast "uint64_t"; pure false)
  let (kind,e) ← paren (formula {precision:=p,inputs})
  guard (isNumber == (kind == .number))
  return (kind,e)

def inlineBody (p : Precision) : Read Function := do
  keyword "VV_IEEE_CONTRACT_BEGIN"
  let (f,vs) ← parameters
  let some result := vs.getLast? | failure
  punct "{"
  let n := vs.length-1
  let gs ← checks vs n
  let inputs ← (List.range n).mapM (localInput vs)
  let (shape,e) ← assignment vs n (inlineValue p inputs)
  observe result
  finish
  keyword "VV_IEEE_CONTRACT_END"
  return ⟨f,vs,gs,⟨.expression,p,inputs,[e],[shape]⟩⟩

end Vive.C.Floating.Ambient.Formula
