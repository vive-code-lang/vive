-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Decisions

/-! Select a field or index from its receiver type. Host views retain
    the declared path at every step. Indexed storage obtains a loan
    for the selected cell, releases it after the copy and publishes a
    replacement through the receiver's checked exchange. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site Expr)

private def hostStep (path : Surface.Host.Path) (base : Input) (coordinate : Option Input)
    (target : Option String) : Read String := do
  let some step := path.steps.back? | throw "expected a host selection"
  let some storage := Surface.Host.storage path.type | throw "unknown host field representation"
  let from_ ← base.eval none
  let directly := (← target.mapM typeOf).join == some storage
  let dst ← result (if directly then target else none) storage
  match step with
  | .field site owner field _ => effect site "field" [dst, from_, owner ++ "." ++ field]
  | .index site _ _ =>
    let some pos := coordinate | throw "missing host index"
    effect site "get" [dst, from_, ← pos.word] .propagate
  | .length site => effect site "len" [dst, from_]
  if directly then return dst
  put base.term.site target dst

private def cell (site : Site) (base : Expr) (pos : Input) (kind elem : String)
    (target : Option String) : Read String := do
  let (root, fields) ← address base
  let buf ← if fields.isEmpty then pure root else borrow site base none
  let dst ← result target elem
  if kind == "view" then
    effect site "view.read" [dst, buf, ← pos.word] .propagate
  else
    let loan ← temporary ("ref<" ++ elem ++ ">")
    let get_ := if kind == "buffer" then "buffer.borrow" else kind ++ ".get"
    effect site get_ [loan, buf, ← pos.word] .propagate
    effect site "dup" [dst, loan]
    effect site "drop" [loan]
    if !fields.isEmpty then effect site "drop" [buf]
  return dst

def readPlace (e : Expr) (base : Input) (index : Option Input) (dst : Option String) : Read String := do
  if let some path ← hostPath? e then return ← hostStep path base index dst
  let some pos := index | projection e dst
  if let some (kind, elem) ← indexed? base.term then
    return ← cell e.site base.term pos kind elem dst
  load e.site base.term pos.word dst

def replaceCell? (site : Site) (base : Expr) (offset rhs : Input) : Read Bool := do
  let some (kind, elem) ← indexed? base | return false
  let (root, fields) ← address base
  let at_ ← holdBefore offset.term (← offset.word) rhs.term
  let item ← temporary elem
  discard <| rhs.eval (some item)
  consumes [at_]
  let op := if kind == "view" then "view.write" else kind ++ ".exchange"
  effect site op [".".intercalate (root :: fields), at_.saved, item] .propagate
  effect site "clear" [item]
  return true

end Vive.Compiler.Correspondence.Framed
