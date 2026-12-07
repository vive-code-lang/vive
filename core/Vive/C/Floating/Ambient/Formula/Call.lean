-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Ambient.Formula.Helper
import Vive.C.Floating.Ambient.Formula.Inline

/-!
# Binding a private scalar or aggregate helper to its Boolean adapter

The call names the inspected helper and supplies every checked
operand through its native conversion. For an aggregate, the
completed return value is staged before any result pointer is
written. Each field is published to the matching destination
using a bitcast, predicate normalization or integer transport.
-/

namespace Vive.C.Floating.Ambient.Formula

open IEEE IEEE.Ambient.Formula
open Scalar (Variable)
open Reader

private def invoke (fn : Helper) (vs : List Variable) : Read Unit := do
  keyword fn.symbol
  paren do
    for (kind,j) in fn.inputs.zipIdx do
      if j > 0 then punct ","
      passed vs j kind

private def publish (p : Precision) (fn : Helper) (vs : List Variable) : Read Unit := do
  let n := fn.inputs.length
  match fn.result with
  | .scalar k =>
    let value := encoded p k (invoke fn vs)
    assignment vs n (issued value <|> value)
  | .aggregate tag kinds =>
    keyword "const"
    structureType tag
    keyword "values"
    punct "="
    invoke fn vs
    punct ";"
    for (k,i) in kinds.zipIdx do
      assignment vs (n+i) (encoded p k (member i))

def called (p : Precision) : Read Function := do
  let fn ← helper p
  let (f,vs) ← parameters
  guard (fn.symbol = f ++ "_fp_expr")
  punct "{"
  let gs ← checks vs fn.inputs.length
  publish p fn vs
  finish
  return ⟨f,vs,gs,⟨fn.policy,p,fn.inputs,fn.terms,fn.result.kinds⟩⟩

def function (p : Precision) : Read Function := inlineBody p <|> called p

def readFunction (src : String) : Option Function :=
  (complete (function .binary32 <|> function .binary64) src).filter (fun f => f.signature)

theorem signature_of_read (h : readFunction text = some f) : f.signature := of_decide_eq_true (Option.filter_eq_some.mp h).2

end Vive.C.Floating.Ambient.Formula
