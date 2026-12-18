-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Normalize

/-! The declaration reader and directive prepasses share the same instruction body marker. -/
namespace Vive.Source.Headers
open Surface

/-- The optional local name gives Core instructions access to an
    anonymous result. It never becomes a label at a call site. -/
structure CoreBody where
  first : Nat
  result? : Option Token
  afterKeyword : 2 ≤ first

def coreBody? (ts : Array Token) : Option CoreBody :=
  let named := ts[ts.size-2]?.any (·.text == ")")
  let i := ts.size - (if named then 6 else 3)
  if h : 2 ≤ i then do
    guard (ts[i]?.any (fun t => t.lexical && t.text == "=") && ts[i+1]?.any (fun t => t.lexical && t.text == "core"))
    let kind := if ts[0]!.text == "pub" then ts[1]! else ts[0]!
    guard (!["extern","asm"].contains kind.text && !(Frame.Logical.bodyMarker? ts).isSome)
    guard (!named || ts[i+2]?.any (fun t => t.lexical && t.text == "(") && ts[i+4]!.lexical)
    return ⟨i, if named then ts[i+3]? else none, h⟩
  else none

end Vive.Source.Headers
