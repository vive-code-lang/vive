-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Ranges
import Vive.C.Scalar.Lexer

/-! Read the direct and cached range guards in a C wrapper. A cache
    entry is introduced by the successful open immediately following
    its declaration. Later tests resolve the actual cached variables
    to their original operand regions. -/
namespace Vive.C.Views.Guards
open Scalar (Tokens)

abbrev Extent := Tokens → Option (Region × Tokens)
abbrev Reject := Tokens → Option Tokens
abbrev Cache := List (String × Region)

def helpers := ["vv_byte_range_valid","vv_byte_ranges_overlap","vv_addr_range_open","vv_addr_ranges_overlap"]

private def atom (e : Extent) (cache : Cache) : Tokens → Option (Test × Tokens)
  | .symbol "!" :: .name "vv_byte_range_valid" :: .symbol "(" :: tail => do
    let (v,.symbol ")" :: tail) ← e tail | none
    return (⟨.valid v,false⟩,tail)
  | .name "vv_byte_ranges_overlap" :: .symbol "(" :: tail => do
    let (a,.symbol "," :: tail) ← e tail | none
    let (b,.symbol ")" :: tail) ← e tail | none
    return (⟨.apart a b,false⟩,tail)
  | .name "vv_addr_ranges_overlap" :: .symbol "(" :: .name i :: .symbol "," :: .name j :: .symbol ")" :: tail => do
    return (⟨.apart (← cache.lookup i) (← cache.lookup j),true⟩,tail)
  | _ => none

private def disjunction (e : Extent) (cache : Cache) : Nat → Tokens → Option (List Test × Tokens)
  | 0,_ => none
  | k+1,ts => do
    let (one,tail) ← atom e cache ts
    match tail with
    | .symbol ")" :: tail => return ([one],tail)
    | .symbol "||" :: tail =>
      let (more,tail) ← disjunction e cache k tail
      return (one::more,tail)
    | _ => none

private def opening (e : Extent) : Tokens → Option ((String × Region) × Tokens)
  | .name "vv_addr_range" :: .name id :: .symbol ";" :: .name "if" :: .symbol "(" :: .symbol "!" ::
    .name "vv_addr_range_open" :: .symbol "(" :: .symbol "&" :: .name dest :: .symbol "," :: ts => do
    guard (Scalar.Lexer.identifier id && id == dest)
    let (r,.symbol ")" :: .symbol ")" :: tail) ← e ts | none
    return ((id,r),tail)
  | _ => none

private def next (e : Extent) (reject : Reject) (cache : Cache) (ts : Tokens) : Option (Cache × List Test × Tokens) := do
  if let some ((name,v),rest) := opening e ts then
    guard ((cache.lookup name).isNone)
    return ((name,v)::cache,[⟨.valid v,true⟩],← reject rest)
  let .name "if" :: .symbol "(" :: rest := ts | none
  let (checks,tail) ← disjunction e cache rest.length rest
  return (cache,checks,← reject tail)

private def sequence (e : Extent) (reject : Reject) : Nat → Cache → Tokens → Cache × List Test × Tokens
  | 0,cache,ts => (cache,[],ts)
  | k+1,cache,ts => match next e reject cache ts with
    | none => (cache,[],ts)
    | some (cs,tests,rest) =>
      let (final,more,tail) := sequence e reject k cs rest
      (final,tests ++ more,tail)

/-- The caller supplies its grammar for an address and byte extent
    and its own form of early refusal. -/
def parse (e : Extent) (reject : Reject) (ts : Tokens) : List String × List Test × Tokens :=
  let (cache,tests,rest) := sequence e reject ts.length [] ts
  (cache.map Prod.fst,tests,rest)

end Vive.C.Views.Guards
