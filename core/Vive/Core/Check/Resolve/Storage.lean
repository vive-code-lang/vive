-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.BufferOps
import Vive.Core.Check.SparseOps

/-! Resolve indexed storage, bulk buffer operations and compaction cursors. -/
namespace Vive.Core.Check

def resolveStorageOp (records : List Record) (d : OperandScope) (words : List String) : Result Op := do
  if (words.headD "").startsWith "slots." then return ← resolveSparseOp records d words
  let op ← resolveBufferOp d words
  if let some (dst,properties) := Requirements.bulkUses op then
    let elem ← bufferElem d dst
    properties.forM (fun k => k.check records elem)
  return op

def compactElem (d : OperandScope) (i : Nat) : Result Ty := do
  let .compact t := (d.slot i).ty | throw "expected a compaction cursor"
  return t

def resolveCompactOp (records : List Record) (d : OperandScope) (words : List String) : Result Op := do
  let i := d.index
  let w := d.word
  let dst := fun n => d.typed n .word
  let buffer := bufferSlot d
  match words with
  | [op@"compact.len", out, source] | [op@"compact.last", out, source] =>
    let src ← i source
    match (d.slot src).ty with
    | .compact t | .ref (.compact t) =>
      if op == "compact.len" then return .len (← dst out) src
      else return .compactLast (← d.ref out t) src
    | _ => throw s!"{op} requires a compaction cursor or a reference to one"
  | ["compact.open", dst, src] =>
    let b ← buffer src
    return .compactOpen (← d.typed dst (.compact (← bufferElem d b))) b (.lit 0)
  | ["compact.open", dst, src, start] =>
    let b ← buffer src
    return .compactOpen (← d.typed dst (.compact (← bufferElem d b))) b (← w start)
  | ["compact.close", dst, src] =>
    let c ← i src
    return .compactClose (← d.typed dst (.buf (← compactElem d c))) c
  | [op@"compact.next", src, item] | [op@"compact.next_back", src, item] | [op@"compact.keep", src, item] =>
    let c ← i src
    let j ← d.typed item (← compactElem d c)
    if op == "compact.keep" then return .compactKeep c j
    return if op == "compact.next_back" then .compactNextBack c j else .compactNext c j
  | _ => resolveStorageOp records d words

end Vive.Core.Check
