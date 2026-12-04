-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Scalar.Header.Tokens

/-! Read the unconditional copy in a guarded byte map. The successful
    jump leaves the scope before the emitted per-element slow loop.
    Its internal label is skipped with the rest of the scope. -/
namespace Vive.C.Views.Copy
open Scalar (Tokens)
open Scalar.Header (consume)

structure Plan where
  minimum : UInt64
  size : String
  read : String
  written : String
  source : String
  target : String
  exit : String
  fallback : String
  deriving DecidableEq, Repr

private def name : Tokens → Option (String × Tokens)
  | .name s :: rest => some (s,rest)
  | _ => none

private def remaining : Nat → Tokens → Option (String × Tokens)
  | _,[] => none
  | n,.symbol "{" :: tail => remaining (n+1) tail
  | n+1,.symbol "}" :: tail => remaining n tail
  | 0,.symbol "}" :: tail => do
    let .name label :: .symbol ":" :: _ := tail | none
    return (label,tail)
  | n,_::tail => remaining n tail

private def start (ts : Tokens) : Option (String × UInt64 × Tokens) := do
  let rest ← consume "if (" ts
  let (size,rest) ← name rest
  let .number k :: .symbol "&&" :: rest ← consume "/ 1 >=" rest | none
  guard (k ≤ 0x7fffffff)
  return (size,k.toUInt64,rest)

private def zero (ts : Tokens) : Option (String × Tokens) := do
  let (s,rest) ← name ts
  return (s,← consume "== 0 &&" rest)

private def bounds (size : String) (ts : Tokens) : Option (String × String × Tokens) := do
  let (src,rest) ← name (← consume (size ++ " ==") ts)
  let (dst,rest) ← name (← consume s!".len && {size} % 1 == 0 && {size} / 1 <=" rest)
  return (src,dst,← consume ".len / 1) { const size_t elements =" rest)

private def operation (size read written src dst : String) (ts : Tokens) : Option Tokens := do
  let rest ← consume ("(size_t)" ++ size ++ " / 1; {") ts
  let rest ← consume s!"vv_copy_disjoint({dst}.data, {src}.data, (size_t){size});" rest
  consume s!"{read} = {size}; {written} = elements * 1; goto" rest

def parse (ts : Tokens) : Option (Plan × Tokens) := do
  let (size,minimum,rest) ← start ts
  let (read,rest) ← zero rest
  let (written,rest) ← zero rest
  let (source,target,rest) ← bounds size rest
  let (exit,rest) ← name (← operation size read written source target rest)
  let (fallback,rest) ← remaining 0 (← consume "; }" rest)
  return (⟨minimum,size,read,written,source,target,exit,fallback⟩,rest)

end Vive.C.Views.Copy
