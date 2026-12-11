-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.WordOpcodes
import Vive.Core.Check.BufferOps
import Vive.Core.Check.SparseOps

/-! Resolve structural keys, word arithmetic and bulk storage. -/
namespace Vive.Core.Check

def resolveStorageOp (records : List Record) (d : OperandScope) (words : List String) : Result Op := do
  if (words.headD "").startsWith "slots." then return ← resolveSparseOp records d words
  let op ← resolveBufferOp d words
  if let some (dst,properties) := Requirements.bulkUses op then
    let elem ← bufferElem d dst
    properties.forM (fun k => k.check records elem)
  return op

def resolveWordOp (p : Program) (d : OperandScope) (words : List String) : Result Op := do
  let w := d.word
  let dst := fun n => d.typed n .word
  match words with
  | ["select.nz", x, test, yes, no] =>
    return .select .eq (← dst x) (← w test) (.lit 0) (← w no) (← w yes)
  | [fn, x, a, b, yes, no] =>
    let ["select", cmp] := fn.splitOn "." | resolveStorageOp p.records d words
    let some op := wordCmp cmp | resolveStorageOp p.records d words
    return .select op (← dst x) (← w a) (← w b) (← w yes) (← w no)
  | [fn, x, a, b] =>
    let some op := wordBin fn | resolveStorageOp p.records d words
    return .bin op (← dst x) (← w a) (← w b)
  | [fn, a, b] =>
    let some op := wordCmp fn | resolveStorageOp p.records d words
    return .cmp op (← w a) (← w b)
  | _ => resolveStorageOp p.records d words

/-- Resolve structural comparisons and hashes before ordinary word operations.
    Comparing words emits a native scalar order instruction. -/
def resolveKeyOrWordOp (p : Program) (d : OperandScope) (words : List String) : Result Op := do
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
    return .equal j (← d.typed b t)
  | ["value.cmp", out, a, b] =>
    let j ← i a; let t := (d.slot j).ty; Requirements.Property.key.check p.records t
    let k ← d.typed b t
    if t == .word then return .bin .order (← dst out) (.reg j) (.reg k)
    return .compareKeys (← dst out) j k
  | _ => resolveWordOp p d words

end Vive.Core.Check
