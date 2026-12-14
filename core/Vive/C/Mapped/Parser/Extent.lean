-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Ranges
import Vive.C.Reader
import Vive.C.Views.Public.Guards

/-! Read address and extent expressions in the actual C function.
The member paths in sizeof, the product and the capacity test must
identify the same count and the same element type. -/
namespace Vive.C.Mapped.Parser
open Scalar (Tokens)

private def members : Tokens → Option (List String × Tokens)
  | .symbol "." :: .name field :: ts => do
    guard (Scalar.Lexer.identifier field)
    let (names,rest) ← members ts
    return (field::names,rest)
  | ts => some ([],ts)

def place : Tokens → Option (Place × Tokens)
  | .symbol "(" :: .name root :: .symbol ")" :: .symbol "->" :: .name first :: ts => do
    guard (Scalar.Lexer.identifier first)
    let (path,rest) ← members ts
    return (⟨root,first::path⟩,rest)
  | .symbol "(" :: .symbol "*" :: .symbol "(" :: .name root :: .symbol ")" :: .symbol ")" :: ts =>
    some (.object root,ts)
  | _ => none

private def stride : Read Place := Read.after "sizeof(" place <* Read.skip "[0])"

private def counted : Read Area := do
  let data ← place
  let n ← Read.after ", (size_t)" place
  Read.equal (Read.after "*" stride) data
  return .buffer (.counted data n)

private def object : Read Area := do
  let p ← place
  Read.equal (Read.after ", sizeof(" place) p
  Read.skip ")"
  return .object p

def area (tokens : Tokens) : Option (Area × Tokens) :=
  match tokens with
  | .name ptr :: .symbol "," :: .name "sizeof" :: .symbol "*" :: .name obj :: ts => do
    guard (ptr == obj)
    return (.object (.object ptr),ts)
  | .name ptr :: .symbol "," :: .name count :: .symbol "*" :: .name "sizeof" :: .symbol "*" :: .name obj :: ts => do
    guard (ptr == obj)
    return (.buffer (.parameter ptr count),ts)
  | .name ptr :: .symbol "," :: .name count :: ts => some (.bytes ptr count,ts)
  | .symbol "&" :: ts => object ts
  | _ => counted tokens

private def capacity : Read Limit := do
  let n ← place
  Read.equal (Read.after "!= 0 && !(" place) n
  Read.equal (Read.after "> 0)) || (uintmax_t)" place) n
  let data ← Read.after "> SIZE_MAX /" stride
  return .capacity (.counted data n)

def limit : Read Limit
  | .symbol "!" :: .name "vv_byte_range_valid" :: .symbol "(" :: ts => do
    let (.object ⟨name,[]⟩,.symbol ")" :: rest) ← area ts | none
    return (.root name,rest)
  | .name count :: .symbol ">" :: .name "SIZE_MAX" :: .symbol "/" :: .name "sizeof" :: .symbol "*" :: .name p :: ts =>
    some (.capacity (.parameter p count),ts)
  | .symbol "(" :: ts => capacity ts
  | _ => none

def resolve (scope : Footprints) (ts : Tokens) : Option (Views.Region × Tokens) := do
  let (a,rest) ← area ts
  return (← scope.lookup a,rest)

theorem resolved {scope : Footprints} (match_ : resolve scope ts = some (r,tail))
    (typed : scope.Sized h) (pass : scope.Ready h) (bounded : scope.bounded) :
    ∃ a, area ts = some (a,tail) ∧ r ∈ scope.regions ∧
      (r.range (scope.addresses h)).base = a.base h ∧ (r.range (scope.addresses h)).size.toNat = a.extent h := by
  obtain ⟨⟨a,_⟩,parsed,rest⟩ := Option.bind_eq_some.mp match_
  obtain ⟨_,hit,same⟩ := Option.bind_eq_some.mp rest
  cases same
  exact ⟨a,parsed,scope.resolves typed pass bounded hit⟩

private def limits (reject : Views.Guards.Reject) : Nat → Tokens → Option (List Limit × Tokens)
  | 0,ts => some ([],ts)
  | n+1,.name "if" :: .symbol "(" :: ts
  | n+1,.name "VV_IF_INVALID" :: .symbol "(" :: ts => do
    let (t,.symbol ")" :: ts) ← limit ts | none
    let (more,rest) ← limits reject n (← reject ts)
    return (t::more,rest)
  | _,_ => none

def guards (scope : Footprints) (reject : Views.Guards.Reject) (ts : Tokens) :
    Option (List String × Guards × Tokens) := do
  let (early,before,ts) := if scope.limits.isEmpty then ([],[],ts)
    else Views.Guards.parse (resolve {results := scope.results}) reject ts
  let (checks,ts) ← limits reject scope.limits.length ts
  let (cache,after_,rest) := Views.Guards.parse (resolve scope) reject ts
  return (early ++ cache,⟨before,checks,after_⟩,rest)

end Vive.C.Mapped.Parser
