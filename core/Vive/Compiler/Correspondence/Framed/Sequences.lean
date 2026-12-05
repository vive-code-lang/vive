-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Values

/-! S-FRAME-001. Consecutive fields share one initial offset. A
    successful field advances an editable cursor before evaluating the
    next field. A checked action takes its refusal edge before the
    advance, exposing the complete prefix that preceded it. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site Token Expr)

inductive Position where
  | literal (offset : Nat)
  | relative (base : String) (distance : Nat)
  | cursor (token : Token) (place : String)

private def position (x : Expr) : Read Position := do
  if let .literal _ n := x then return .literal n
  if let .unary t (.name k) := x then
    if t.text == "edit" then
      let place ← name k.text
      request place .edit
      return .cursor k place
  let s ← temporary
  discard <| valueInto x s
  return .relative s 0

private def Position.offset (site : Site) : Position → Read String
  | .literal x => pure (toString (min x Surface.wordMax))
  | .cursor _ p | .relative p 0 => pure p
  | .relative start n => do
    let p ← temporary
    effect site "add" [p, start, toString n]
    return p

private def Position.advance (site : Site) (index : String) (width : Nat) : Position → Read Position
  | .literal n => pure (.literal (n+width))
  | .relative start n => pure (.relative start (n+width))
  | .cursor t dst => do
    effect site "add" [dst, index, toString width]
    return .cursor t dst

private def Field.access (receiver : String) (tag : Token) (pos : Position) (field : Field) : Read Position := do
  let site := tag.toSite
  let layout ← liftM (Core.ByteLayout.parse tag.text)
  let index ← pos.offset site
  let selected ← match field with
    | .read n => do
      let dst ← ensure n.text "word"
      effect n.toSite "bytes.read" [dst, receiver, index, tag.text] .propagate
      pure index
    | .write e => do
      let (i, v) ← match pos with
        | .cursor t _ => pair (.name t) e
        | _ => do pure (index, ← wordInput e)
      effect site "bytes.write" [receiver, i, tag.text, v] .propagate
      pure i
  pos.advance site selected layout.bytes

def fields (base : Token) (start : Expr) (xs : List (Token × Field)) : Read Unit := do
  let receiver ← name base.text
  discard <| xs.foldlM (fun pos (tag, x) => x.access receiver tag pos) (← position start)

end Vive.Compiler.Correspondence.Framed
