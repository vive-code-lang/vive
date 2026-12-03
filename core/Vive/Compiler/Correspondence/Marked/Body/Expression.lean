-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Call
import Vive.Compiler.Correspondence.Marked.Body.Arithmetic

namespace Vive.Compiler.Correspondence.Marked.Body

def truth (d : Datum) : Action Bool := do
  test ⟨.eq, ← word d, .literal 1⟩

def boolean (b : Bool) := Datum.atom (.literal (if b then 1 else 0))

private def binary (c : Expression.Source) (site : Surface.Site) (op : String) (a b : Datum) : Action Datum := do
  let x ← word a
  let y ← word b
  if let some kind := operation op then return ← number c site kind x y
  let value ← match op with
    | "==" => test ⟨.eq, x, y⟩
    | "!=" => not <$> test ⟨.eq, x, y⟩
    | "<" => test ⟨.lt, x, y⟩
    | "<=" => test ⟨.le, x, y⟩
    | ">" => test ⟨.lt, y, x⟩
    | ">=" => test ⟨.le, y, x⟩
    | _ => missing s!"unsupported operator '{op}'"
  return boolean value

def pattern (types : Surface.TypeEnv) (tag : Surface.Token) (names : Array Surface.Token)
    (v : Datum) : Action Bool := do
  let (label, fields) ← arm types v
  if tag.tagName != label then return false
  for (n, data) in names.toList.zip fields do
    if n.text != "_" then bindName n data
  return true

/-- Evaluate subexpressions and actuals from left to right. Propagation
observes the pending duties left by the operand's calls. -/
def eval (c : Expression.Source) (expr : Surface.Expr) : Action Datum := do
  match expr with
  | .literal _ w => return .atom (.literal w.toUInt64)
  | .boolean _ v => return boolean v
  | .name tok => lookup tok.text
  | .field root t => field c.types t.text (← eval c root)
  | .binary op lhs rhs =>
    let x ← eval c lhs
    if op.text == "&&" then
      if ← truth x then return ← eval c rhs else return boolean false
    if op.text == "||" then
      if ← truth x then return boolean true else return ← eval c rhs
    binary c op.toSite op.text x (← eval c rhs)
  | .propagate tok arg => active c tok.toSite .propagation (← eval c arg)
  | .call name args =>
    let values ← args.toList.attach.mapM fun arg => eval c arg.val
    call c name.toSite values
  | .matchValue tok e arms =>
    let value ← eval c e
    let selected ← inScope do
      for arm in arms.toList.attach do
        if ← pattern c.types arm.val.1 arm.val.2.1 value then
          return ← eval c arm.val.2.2.2
      missing "missing Result arm"
    let some ty := c.fn.exprs[tok.toSite.key]? | missing "missing match type"
    inspect c.types tok.toSite ty.type selected
    return selected
  | _ => missing s!"unsupported expression on line {expr.site.line}"
termination_by sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · have sm := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp arg.property)
    omega
  · obtain ⟨⟨x, y, z, body⟩, mem⟩ := arm
    have sm := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp mem)
    simp at sm ⊢
    omega

end Vive.Compiler.Correspondence.Marked.Body
