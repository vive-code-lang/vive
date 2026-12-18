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

private def Field.access (receiver op : String) (tag : Token) (pos : Position) (field : Field) : Read Position := do
  let site := tag.toSite
  let some format := Core.PackedFormat.scalar? tag.text | throw "unknown packed layout"
  let index ← pos.offset site
  let selected ← match field with
    | .read n => do
      let dst ← outputPlace n.text (Surface.Frame.packedValueType format)
      discard <| packedRead n.toSite format.precision (some dst) fun bits =>
        effect n.toSite op [bits, receiver, index, format.layout.spelling] .propagate
      pure index
    | .write e => do
      let (i, v) ← match pos with
        | .cursor t _ => packedPair (.name t) e format.precision
        | _ => do pure (index, ← format.precision.elim (wordInput e) (floatPayload e))
      effect site op [receiver, i, format.layout.spelling, v] .propagate
      pure i
  pos.advance site selected format.layout.bytes

def fields (base : Token) (start : Expr) (xs : List (Token × Field)) : Read Unit := do
  let editing := xs.head?.any fun (_,field) => field matches .write ..
  withPackedSource (.name base) editing fun receiver op => do
    discard <| xs.foldlM (fun pos (tag,x) => x.access receiver op tag pos) (← position start)

end Vive.Compiler.Correspondence.Framed
