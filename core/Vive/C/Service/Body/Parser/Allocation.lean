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
  | "vv_owner_new",ts => some (.fresh .zeroed [],ts)
  | "vv_owner_overwrite",ts => some (.fresh .overwrite [],ts)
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

private def u64 : Parse Nat
  | .name "UINT64_C" :: .symbol "(" :: .number n :: .symbol ")" :: rest =>
    if n < 2^64 then some (n,rest) else none
  | _ => none

private def clearCell (vs : Vars) (dst : Nat) : Parse (Nat × Nat) := fun ts => do
  let (i,.symbol "[" :: ts) ← Mapped.Body.Parser.part vs "data" ts | none
  guard (i == dst)
  let (j,.symbol "]" :: .symbol "=" :: .number 0 :: .symbol ";" :: ts) ← u64 ts | none
  return ((j,1),ts)

private def clearRun (vs : Vars) (dst : Nat) : Parse (Nat × Nat) := fun ts => do
  let (.load (.outer (.field p "data")),.symbol "+" :: ts) ← Scalar.Parser.operand {} ts | none
  guard (vs.id? p == some dst)
  let (start,.symbol "," :: .number 0 :: .symbol "," :: ts) ← u64 ts | none
  let (count,.symbol "*" :: .name "sizeof" :: .symbol "(" :: .name "uint64_t" :: .symbol ")" :: .symbol ")" :: .symbol ";" :: rest) ← u64 ts | none
  return ((start,count),rest)

private def fill (vs : Vars) (dst : Nat) : Parse (Nat × Nat)
  | .symbol "(" :: .name "memset" :: .symbol ")" :: .symbol "(" :: ts => clearRun vs dst ts
  | ts => clearCell vs dst ts

private def clears (vs : Vars) (dst : Nat) : Nat → Tokens → List (Nat × Nat) × Tokens
  | 0,ts => ([],ts)
  | k+1,ts =>
    if let some (x,ts) := fill vs dst ts then
      let (xs,tail) := clears vs dst k ts
      (x::xs,tail)
    else ([],ts)

private def withClears (vs : Vars) (dst : Nat) (how : Allocation) (ts : Tokens) : Allocation × Tokens :=
  match how with
  | .fresh flavor _ =>
    let (segments,tail) := clears vs dst ts.length ts
    (.fresh flavor segments,tail)
  | other => (other,ts)

private def ownerArg (vs : Vars) : Parse Nat := fun ts => do
  let (dst,.symbol "," :: ts) ← pointer vs ts | none
  guard (vs.type? dst == some .owner)
  return (dst,ts)

private def issueOwner (vs : Vars) (i dst : Nat) (size : Expr) (kind : Allocation) : Parse Last := fun ts => do
  let (no,ts) ← jump ts
  let (kind,.name "vv_issue_owner" :: .symbol "(" :: ts) := withClears vs dst kind ts | none
  let (j,.symbol "," :: ts) ← bank ts | none
  let (out,.symbol ")" :: .symbol ";" :: ts) ← pointer vs ts | none
  guard (i == j && dst == out)
  let (yes,ts) ← jump ts
  return (.allocate i dst size kind yes no,ts)

private def acquireOwner (vs : Vars) : Parse Last := fun ts => do
  let ((i,size),ts) ← allowed ts
  let (b,.symbol "->" :: .name "next" :: .symbol "!=" :: .name "UINT64_MAX" :: .symbol "&&" :: .name fn :: .symbol "(" :: ts) ← bank ts | none
  guard (i == b)
  let (dst,ts) ← ownerArg vs ts
  let (kind,ts) ← make fn ts
  let (n,.symbol ")" :: .symbol ")" :: .symbol ")" :: ts) ← expression ts | none
  guard (n == size)
  issueOwner vs i dst size kind ts

private def growOwner (vs : Vars) : Parse Last := fun ts => do
  let ((i,size),.name "vv_owner_grow" :: .symbol "(" :: ts) ← allowed ts | none
  let (dst,ts) ← ownerArg vs ts
  let (n,.symbol ")" :: .symbol ")" :: ts) ← expression ts | none
  guard (n == size)
  let (yes,ts) ← jump ts
  let (no,ts) ← jump ts
  return (.allocate i dst size .grow yes no,ts)

def allocate (vs : Vars) : Parse Last
  | .name "if" :: .symbol "(" :: .symbol "!" :: .symbol "(" :: ts => acquireOwner vs ts
  | .name "if" :: .symbol "(" :: ts => growOwner vs ts
  | _ => none

private def range (vs : Vars) (ts : Tokens) : Option ((Nat × Expr) × Tokens) := do
  let (i,.symbol "," :: ts) ← Mapped.Body.Parser.part vs "data" ts | none
  let (j,.symbol "," :: ts) ← Mapped.Body.Parser.part vs "len" ts | none
  guard (i == j && vs.type? i == some .owner)
  let (offset,.symbol "," :: ts) ← expression ts | none
  return ((i,offset),ts)

def copyCells (vs : Vars) : Parse Last
  | .name "if" :: .symbol "(" :: .name "vive_copy_cells" :: .symbol "(" :: ts => do
    let ((dst,d),ts) ← range vs ts
    let ((src,s),ts) ← range vs ts
    let (n,.symbol "," :: ts) ← expression ts | none
    let (disjoint,.symbol ")" :: .symbol ")" :: ts) ← flag ts | none
    let (yes,ts) ← jump ts
    let (no,ts) ← jump ts
    return (.copy ⟨dst,src,d,s,n,disjoint⟩ yes no,ts)
  | _ => none

end Vive.C.Service.Body.Parser
