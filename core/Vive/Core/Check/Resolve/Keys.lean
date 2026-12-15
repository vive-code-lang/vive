-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Operands

/-! Resolve structural comparisons and hashes. Word comparisons use scalar ordering. -/
namespace Vive.Core.Check

def resolveKeyOp (p : Program) (d : OperandScope) (words : List String) : Result Op := do
  let i := d.index
  let dst := fun n => d.typed n .word
  match words with
  | [op@"ref.cmp", out, left, right] | [op@"ref.eq", out, left, right] =>
    let l ← i left; let t ← refElem d l
    if op == "ref.cmp" then Requirements.Property.order.check p.records t else Requirements.Property.key.check p.records t
    return .relateRefs (if op == "ref.eq" then .equal else .compare) (← dst out) l (← d.typed right (.ref t))
  | ["ref.hash", a, b] =>
    let src ← i b; Requirements.Property.key.check p.records (← refElem d src)
    return .hashRef (← dst a) src
  | ["value.hash", a, b] =>
    let j ← i b; Requirements.Property.key.check p.records (d.slot j).ty
    return .hash (← dst a) j
  | ["value.eq", a, b] =>
    let j ← i a; let t := (d.slot j).ty; Requirements.Property.key.check p.records t
    let k ← d.typed b t
    if t == .word && a != b then return .cmp .eq (.reg j) (.reg k)
    return .equal j k
  | ["value.cmp", out, a, b] =>
    let j ← i a; let t := (d.slot j).ty; Requirements.Property.key.check p.records t
    let k ← d.typed b t
    if t == .word then return .bin .order (← dst out) (.reg j) (.reg k)
    return .compareKeys (← dst out) j k
  | _ => malformedInstruction words

end Vive.Core.Check
