-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Declaration
import Vive.C.Resources.Shape

/-! Native record fields and fixed arrays. The member name fN
must agree with its declaration ordinal. The element type and
array extent come from the complete typedef. -/
namespace Vive.C.Resources

open Scalar (Tokens)

inductive Layout where
  | product (types : List String)
  | array (count : Nat) (elem : String)
  deriving Repr,DecidableEq

abbrev Types := List (String × Layout)
def memberName (i : Nat) := "f" ++ toString i

private def readFields (n : Nat) (acc : List String) : Tokens → Option (String × Layout)
  | .name ty :: .name f :: .symbol ";" :: ts =>
    if f = memberName n then readFields (n+1) (ty :: acc) ts else none
  | [.symbol "}",.name alias,.symbol ";"] =>
    if 0 < n ∧ Scalar.Lexer.identifier alias then some (alias,.product acc.reverse) else none
  | _ => none

private def fixed (elem : String) : Tokens → Option (String × Layout)
  | [.symbol "[",.number n,.symbol "]",.symbol ";",.symbol "}",.name alias,.symbol ";"] =>
    if 0 < n ∧ n < 2^63 ∧ Scalar.Lexer.identifier alias then some (alias,.array n elem) else none
  | _ => none

private def structure_ : Tokens → Option (String × Layout)
  | .name elem :: .name "data" :: tail => fixed elem tail
  | ts => readFields 0 [] ts

def typedef : Tokens → Option (String × Layout)
  | .name "typedef" :: .name "struct" :: .symbol "{" :: ts => structure_ ts
  | _ => none

def Types.resolve (types : Types) : Nat → String → Option Shape
  | _, "uint64_t" => some .word
  | _, "vv_owner" => some .owner
  | n+1, alias => do
    match ← types.lookup alias with
    | .array count elem => return .array count (← types.resolve n elem)
    | .product members => return .product (.ofList (← members.mapM (types.resolve n)))
  | 0,_ => none

def Types.shape (types : Types) := types.resolve types.length

end Vive.C.Resources
