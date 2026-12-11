-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Ranges
import Vive.C.Scalar.TokenReader

/-! Resolve direct checks and cached endpoints to their original regions.
    A counted opening also establishes the geometry of its parameter. -/
namespace Vive.C.Views.Guards
open Scalar (Tokens)

abbrev Extent := Scalar.TokenReader Region
abbrev Reject := Tokens → Option Tokens
abbrev Cache := List (String × Region)

structure Reader where
  bytes : Extent
  reject : Reject
  elements : Extent := fun _ => none

def helpers := ["VV_IF_INVALID","vv_byte_range_valid","vv_byte_ranges_overlap","vv_addr_range_open","vv_addr_ranges_overlap",
  "vv_element_range_valid","vv_element_range_open"]

private def Reader.valid (r : Reader) (name : String) (cached : Bool) (ts : Tokens) :
    Option (List Nat × Region × Tokens) := do
  if name == (if cached then "vv_addr_range_open" else "vv_byte_range_valid") then
    let (v,tail) ← r.bytes ts
    return ([],v,tail)
  guard (name == (if cached then "vv_element_range_open" else "vv_element_range_valid"))
  let (v,tail) ← r.elements ts
  let .view i _ := v | none
  return ([i],v,tail)

private def atom (r : Reader) (cache : Cache) : Tokens → Option (List Nat × Test × Tokens)
  | .symbol "!" :: .name op :: .symbol "(" :: ts => do
    let (ids,v,.symbol ")" :: tail) ← r.valid op false ts | none
    return (ids,⟨.valid v,false⟩,tail)
  | .name "vv_byte_ranges_overlap" :: .symbol "(" :: ts => do
    let (a,.symbol "," :: ts) ← r.bytes ts | none
    let (b,.symbol ")" :: tail) ← r.bytes ts | none
    return ([],⟨.apart a b,false⟩,tail)
  | .name "vv_addr_ranges_overlap" :: .symbol "(" :: .name i :: .symbol "," :: .name j :: .symbol ")" :: tail => do
    return ([],⟨.apart (← cache.lookup i) (← cache.lookup j),true⟩,tail)
  | _ => none

private def disjunction (r : Reader) (cache : Cache) : Fuel → Tokens → Option (List Nat × List Test × Tokens)
  | .done,_ => none
  | .more k,ts => do
    let (ids,one,tail) ← atom r cache ts
    match tail with
    | .symbol ")" :: tail => return (ids,[one],tail)
    | .symbol "||" :: tail =>
      let (more,tests,tail) ← disjunction r cache (k ()) tail
      return (ids ++ more,one::tests,tail)
    | _ => none

private def next (r : Reader) (cache : Cache) : Tokens → Option (Cache × List Nat × List Test × Tokens)
  | .name "vv_addr_range" :: .name id :: .symbol ";" :: .name check :: .symbol "(" :: .symbol "!" ::
    .name op :: .symbol "(" :: .symbol "&" :: .name dest :: .symbol "," :: ts => do
    guard (check == "if" || check == "VV_IF_INVALID")
    guard (Scalar.Lexer.identifier id && id == dest && (cache.lookup id).isNone)
    let (ids,v,.symbol ")" :: .symbol ")" :: tail) ← r.valid op true ts | none
    return ((id,v)::cache,ids,[⟨.valid v,true⟩],← r.reject tail)
  | .name "if" :: .symbol "(" :: ts
  | .name "VV_IF_INVALID" :: .symbol "(" :: ts => do
    let (ids,tests,tail) ← disjunction r cache (.length ts) ts
    return (cache,ids,tests,← r.reject tail)
  | _ => none

private def sequence (r : Reader) : Fuel → Cache → Tokens → List String × List Nat × List Test × Tokens
  | .done,cache,ts => (cache.map Prod.fst,[],[],ts)
  | .more k,cache,ts => match next r cache ts with
    | none => (cache.map Prod.fst,[],[],ts)
    | some (cs,ids,tests,rest) =>
      let (names,geometry,more,tail) := sequence r (k ()) cs rest
      (names,ids ++ geometry,tests ++ more,tail)

def Reader.parse (r : Reader) (ts : Tokens) := sequence r (.length ts) [] ts

/-- An interface without typed inputs only admits the byte helpers. -/
def parse (e : Extent) (reject : Reject) (ts : Tokens) : List String × List Test × Tokens :=
  let (names,_,tests,rest) := Reader.parse {bytes := e, reject} ts
  (names,tests,rest)

end Vive.C.Views.Guards
