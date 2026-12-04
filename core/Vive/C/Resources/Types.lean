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
  | [.name "unsigned",.name "char",.name "unused",.symbol ";",.symbol "}",.name alias,.symbol ";"] =>
    if Scalar.Lexer.identifier alias then some (alias,.product []) else none
  | .name elem :: .name "data" :: tail => fixed elem tail
  | ts => readFields 0 [] ts

def typedef : Tokens → Option (String × Layout)
  | .name "typedef" :: .name "struct" :: .symbol "{" :: ts => structure_ ts
  | _ => none

inductive Origin where
  | issued (definition : Layout)
  | header (kind : Kind)
  deriving Repr,DecidableEq

def Types.origin (ts : Types) : String → Option Origin
  | "vv_buffer" => some (.header .buffer)
  | "vv_slots" => some (.header .slots)
  | "vv_compact" => some (.header .compact)
  | name => (ts.lookup name).map Origin.issued

theorem origin_issued (h : Types.origin ts alias = some (.issued t)) : ts.lookup alias = some t := by
  unfold Types.origin at h
  split at h <;> simp_all

theorem origin_header (h : Types.origin ts alias = some (.header k)) : alias = k.cType := by
  unfold Types.origin at h
  cases k <;> split at h <;> simp_all [Kind.cType]

mutual
def Types.fits (types : Types) : Shape → String → Bool
  | .word,alias => alias == "uint64_t"
  | .owner,alias => alias == "vv_owner"
  | .array n elem,alias => match types.lookup alias with
    | some (.array m name) => m == n && types.fits elem name
    | _ => false
  | .product members,alias => match types.lookup alias with
    | some (.product fields) => types.members members fields
    | _ => false
  | .store k cast _ elem,alias => alias == k.cType && types.fits elem cast

def Types.members (types : Types) : Shapes → List String → Bool
  | .nil,[] => true
  | .cons t ts,f :: fs => types.fits t f && types.members ts fs
  | _,_ => false
end

end Vive.C.Resources
