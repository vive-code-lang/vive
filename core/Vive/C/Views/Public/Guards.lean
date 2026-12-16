-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Ranges
import Vive.C.Scalar.TokenReader

/-! Resolve direct checks and cached endpoints to their original regions.
    A counted opening also establishes the geometry of its parameter. -/
namespace Vive.C.Views.Guards
open Scalar (Tokens)

abbrev Extent := Scalar.TokenReader Region
abbrev Reject := Tokens → Option Tokens
abbrev Cache := Std.HashMap String Region

structure Reader where
  bytes : Extent
  reject : Reject
  elements : Extent := fun _ => none

def helpers := ["VV_IF_INVALID","vv_byte_range_valid","vv_byte_ranges_overlap","vv_addr_range_open","vv_addr_ranges_overlap",
  "vv_element_range_valid","vv_element_range_open"]

private def Reader.valid (r : Reader) (name : String) (cached : Bool) (ts : Tokens) :
    Option (Option Nat × Region × Tokens) := do
  if name == (if cached then "vv_addr_range_open" else "vv_byte_range_valid") then
    let (v,tail) ← r.bytes ts
    return (none,v,tail)
  guard (name == (if cached then "vv_element_range_open" else "vv_element_range_valid"))
  let (v,tail) ← r.elements ts
  let .view i _ := v | none
  return (some i,v,tail)

private structure Checks where
  geometry : List Nat := []
  tests : List Test := []

private def Checks.record (s : Checks) (test : Test) (element : Option Nat := none) : Checks :=
  ⟨element.elim s.geometry (· :: s.geometry),test :: s.tests⟩

private def atom (r : Reader) (cache : Cache) (s : Checks) : Tokens → Option (Checks × Tokens)
  | .symbol "!" :: .name op :: .symbol "(" :: ts => do
    let (i,v,.symbol ")" :: tail) ← r.valid op false ts | none
    return (s.record ⟨.valid v,false⟩ i,tail)
  | .name "vv_byte_ranges_overlap" :: .symbol "(" :: ts => do
    let ((a,b),tail) ← inline <| Scalar.TokenReader.argumentPair r.bytes ts
    return (s.record ⟨.apart a b,false⟩,tail)
  | .name "vv_addr_ranges_overlap" :: .symbol "(" :: .name i :: .symbol "," :: .name j :: .symbol ")" :: tail => do
    return (s.record ⟨.apart (← cache[i]?) (← cache[j]?),true⟩,tail)
  | _ => none

private def disjunction (r : Reader) (cache : Cache) : Fuel → Checks → Tokens → Option (Checks × Tokens)
  | .done,_,_ => none
  | .more k,s,ts => do
    let (s,tail) ← atom r cache s ts
    match tail with
    | .symbol ")" :: tail => return (s,tail)
    | .symbol "||" :: tail => disjunction r cache (k ()) s tail
    | _ => none

private def next (r : Reader) (cache : Cache) (s : Checks) : Tokens → Option (Option (String × Region) × Checks × Tokens)
  | .name "vv_addr_range" :: .name id :: .symbol ";" :: .name check :: .symbol "(" :: .symbol "!" ::
    .name op :: .symbol "(" :: .symbol "&" :: .name dest :: .symbol "," :: ts => do
    guard (check == "if" || check == "VV_IF_INVALID")
    guard (Scalar.Lexer.identifier id && id == dest && !cache.contains id)
    let (i,v,.symbol ")" :: .symbol ")" :: tail) ← r.valid op true ts | none
    return (some (id,v),s.record ⟨.valid v,true⟩ i,← r.reject tail)
  | .name "if" :: .symbol "(" :: ts
  | .name "VV_IF_INVALID" :: .symbol "(" :: ts => do
    let (s,tail) ← disjunction r cache (.length ts) s ts
    return (none,s,← r.reject tail)
  | _ => none

/-- Commit a guard and expose its cached endpoint only after reading the refusal. -/
def Reader.parse (r : Reader) (ts : Tokens) := go (.length ts) {} [] {} ts
where
  go (fuel : Fuel) (cache : Cache) (names : List String) (s : Checks) (ts : Tokens) :
      List String × List Nat × List Test × Tokens :=
    match fuel,next r cache s ts with
    | .more k,some (some (id,v),more,tail) => go (k ()) (cache.insert id v) (id::names) more tail
    | .more k,some (none,more,tail) => go (k ()) cache names more tail
    | _,_ => (names,s.geometry.reverse,s.tests.reverse,ts)

/-- An interface without typed inputs only admits the byte helpers. -/
def parse (e : Extent) (reject : Reject) (ts : Tokens) : List String × List Test × Tokens :=
  let (names,_,tests,rest) := Reader.parse {bytes := e, reject} ts
  (names,tests,rest)

end Vive.C.Views.Guards
