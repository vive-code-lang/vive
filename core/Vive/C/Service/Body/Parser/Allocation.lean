-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Pieces

/-! Read the allocation test, selected allocator and successful issue
in an observed worker. All repeated slot, bank and size expressions
must denote the same C operands. -/
namespace Vive.C.Service.Body.Parser
open Mapped.Body (Vars)
open Scalar (Tokens Expr)
open Scalar.Parser (jump)

private def items : Nat → Parse (List Expr)
  | 0,_ => none
  | n+1,ts => do
    let (x,ts) ← expression ts
    match ts with
    | .symbol "}" :: ts => return ([x],ts)
    | .symbol "," :: ts =>
      let (xs,ts) ← items n ts
      return (x::xs,ts)
    | _ => none

private def make (fn : String) : Parse Allocation := fun ts =>
  match fn,ts with
  | "vv_owner_new",ts => some (.fresh .zeroed,ts)
  | "vv_owner_overwrite",ts => some (.fresh .overwrite,ts)
  | "vv_owner_from",.symbol "(" :: .name "const" :: .name "uint64_t" :: .symbol "[" :: .symbol "]" :: .symbol ")" :: .symbol "{" :: ts => do
    let (xs,.symbol "," :: ts) ← items ts.length ts | none
    return (.values xs,ts)
  | _,_ => none

private def allowed : Parse (Nat × Expr)
  | .name "vive_allocation_allowed" :: .symbol "(" :: ts => do
    let (i,.symbol "," :: ts) ← bank ts | none
    let (n,.symbol ")" :: .symbol "&&" :: ts) ← expression ts | none
    return ((i,n),ts)
  | _ => none

def allocate (vs : Vars) : Parse Last
  | .name "if" :: .symbol "(" :: .symbol "!" :: .symbol "(" :: ts => do
    let ((i,size),ts) ← allowed ts
    let (b,.symbol "->" :: .name "next" :: .symbol "!=" :: .name "UINT64_MAX" :: .symbol "&&" :: .name fn :: .symbol "(" :: ts) ← bank ts | none
    guard (i == b)
    let (dst,.symbol "," :: ts) ← pointer vs ts | none
    guard (vs.type? dst == some .owner)
    let (kind,ts) ← make fn ts
    let (n,.symbol ")" :: .symbol ")" :: .symbol ")" :: ts) ← expression ts | none
    guard (n == size)
    let (no,.name "vv_issue_owner" :: .symbol "(" :: ts) ← jump ts | none
    let (j,.symbol "," :: ts) ← bank ts | none
    let (out,.symbol ")" :: .symbol ";" :: ts) ← pointer vs ts | none
    guard (i == j && dst == out)
    let (yes,ts) ← jump ts
    return (.allocate i dst size kind yes no,ts)
  | .name "if" :: .symbol "(" :: ts => do
    let ((i,size),.name "vv_owner_grow" :: .symbol "(" :: ts) ← allowed ts | none
    let (dst,.symbol "," :: ts) ← pointer vs ts | none
    guard (vs.type? dst == some .owner)
    let (n,.symbol ")" :: .symbol ")" :: ts) ← expression ts | none
    guard (n == size)
    let (yes,ts) ← jump ts
    let (no,ts) ← jump ts
    return (.allocate i dst size .grow yes no,ts)
  | _ => none

end Vive.C.Service.Body.Parser
