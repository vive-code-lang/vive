-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Pieces
import Vive.C.Mapped.Worker.Parser.Expressions

/-! Read the allocation test, selected allocator and successful issue
in an observed worker. All repeated slot, bank and size expressions
must denote the same C operands. -/
namespace Vive.C.Service.Body.Parser
open Mapped.Body (Vars)
open Scalar (Tokens Expr)
open Scalar.Parser (jump)

open Read

private def make : String → Parse Allocation
  | "vv_owner_new" => pure (.fresh .zeroed [])
  | "vv_owner_overwrite" => pure (.fresh .overwrite [])
  | "vv_owner_from" => do
    let xs ← after "(const uint64_t[]){" (Scalar.TokenReader.commaList "}" expression)
    skip ","
    return .values xs
  | _ => failure

private def allowed : Parse (Nat × Expr) := do
  let i ← after "vv_rt_allocation_allowed(" bank
  let n ← after "," expression
  skip ") &&"
  return (i,n)

private def fill (vs : Vars) (dst : Nat) : Parse (Nat × Nat) := do
  if ← accept "(memset)(" then
    let .field p "data" ← load | failure
    guard (vs.id? p == some dst)
    let start ← after "+" wordConstant
    let count ← after ", 0," wordConstant
    skip "* sizeof(uint64_t));"
    return (start,count)
  equal (Mapped.Body.Parser.part vs "data") dst
  let j ← after "[" wordConstant
  skip "] = 0;"
  return (j,1)

private def ownerArg (vs : Vars) : Parse Nat := do
  let dst ← pointer vs
  guard (vs.type? dst == some .owner)
  skip ","
  return dst

private def issueOwner (vs : Vars) (i dst : Nat) (size : Expr) (kind : Allocation) : Parse Last := do
  let no ← jump
  let how ← match kind with
    | .fresh flavor _ => do pure (Allocation.fresh flavor (← many (fill vs dst)))
    | other => pure other
  equal (after "vv_issue_owner(" bank) i
  equal (after "," (pointer vs)) dst
  return .allocate i dst size how (← target ");") no

private def acquireOwner (vs : Vars) : Parse Last := do
  let (i,size) ← allowed
  equal bank i
  let fn ← after "->next != UINT64_MAX &&" named
  let dst ← after "(" (ownerArg vs)
  let kind ← make fn
  equal expression size
  after ")))" (issueOwner vs i dst size kind)

private def growOwner (vs : Vars) : Parse Last := do
  let (i,size) ← allowed
  let dst ← after "vv_owner_grow(" (ownerArg vs)
  equal expression size
  return .allocate i dst size .grow (← target "))") (← jump)

def allocate (vs : Vars) : Parse Last
  | .name "if" :: .symbol "(" :: .symbol "!" :: .symbol "(" :: ts => acquireOwner vs ts
  | .name "if" :: .symbol "(" :: ts => growOwner vs ts
  | _ => none

private def range (vs : Vars) : Parse (Nat × Expr) := do
  let i ← Mapped.Body.Parser.part vs "data"
  let j ← after "," (Mapped.Body.Parser.part vs "len")
  guard (i == j && vs.type? i == some .owner)
  let offset ← after "," expression
  skip ","
  return (i,offset)

def copyCells (vs : Vars) : Parse Last := do
  let (dst,d) ← after "if (vv_rt_copy_cells(" (range vs)
  let (src,s) ← range vs
  let n ← expression
  let disjoint ← after "," flag
  return .copy ⟨dst,src,d,s,n,disjoint⟩ (← target "))") (← jump)

end Vive.C.Service.Body.Parser
