-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ByteLayout
import Vive.Surface.Lowering.Emit

namespace Vive.Surface.Lowering

private def isView (kind : Kind) := kind matches .bytes | .mutableBytes | .words

private def lengthOp (words : Bool) := if words then "span.len" else "bytes.len"

private def smallLayout (t : Token) : Emit (String × Nat) := do
  let .ok layout := Core.ByteLayout.parse t.text | problem t.toSite "S_TYPE" "unknown packed byte layout"
  if layout == .u8 then problem t.toSite "S_TYPE" "single bytes use an unqualified index"
  return (t.text,layout.bytes)

def incomingView (t : Token) : Emit Binding := do
  let v ← findVar t
  unless isView v.kind do problem t.toSite "S_VIEW" "this read requires an incoming view"
  return v

/-- Load one unsigned word. Domain conversion belongs to the consuming expression. -/
def viewRead? (eval : Expr → Emit Value) (arg : Expr) : Emit (Option Value) := do
  match arg with
  | .index root s idx =>
    if let some t ← typeOf? root then
      unless t matches .view _ do return none
    let (base,layout,width) ← match root with
      | .name t => do
        let v ← incomingView t
        pure (v,none,if v.kind == .words then 8 else 1)
      | .field (.name t) field => do
        let v ← incomingView t
        unless v.kind == .bytes || v.kind == .mutableBytes do problem s "S_TYPE" "packed loads require Bytes"
        let (l,w) ← smallLayout field
        pure (v,some l,w)
      | _ => problem s "S_VIEW" "expected an incoming view"
    let i ← typed s (← eval idx) .word
    let r ← slot
    let op := if base.kind == .words then "span.load" else if layout.isSome then "bytes.read" else "bytes.load"
    emit s ([op,r,base.name,i.operand] ++ layout.toList ++ ["else",← refusal])
    return some {operand := r, upper := 2^(8*width)-1}
  | .field (.name t) field =>
    let v ← findVar t
    unless isView v.kind do return none
    unless field.text == "len" do problem field.toSite "S_TYPE" "expected len"
    let r ← slot
    emit field.toSite [lengthOp (v.kind == .words),r,v.name]
    return some {operand := r}
  | _ => return none

/-- Check the window at the argument site, before evaluating any later argument
    or opening a child borrow. The extent and endpoints use the parent's units. -/
def windowCount (site : Site) (words : Bool) (parent first stop : String) : Emit String := do
  let extent ← slot
  let count ← slot
  emit site ["le",first,stop,"else",← refusal]
  emit site [lengthOp words,extent,parent]
  emit site ["le",stop,extent,"else",← refusal]
  emit site ["sub",count,stop,first]
  return count

end Vive.Surface.Lowering
