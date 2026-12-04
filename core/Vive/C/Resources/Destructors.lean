-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Types
import Vive.C.Destructors
import Vive.C.Resources.Traversal

/-! Destructors call a named helper on a member address or
iterate over a fixed array in descending order. Retain the raw
selectors and helper names for type-directed resolution. -/
namespace Vive.C.Resources

open Scalar (Tokens)
open Scalar.Header (consume)

inductive Action where
  | field (base : String) (position : Nat) (callee : String)
  | store (kind : Kind) (visit : Option Call)
  | reverse (base : String) (count : Nat) (callee : String)
  deriving Repr,DecidableEq

private def position (name : String) := do
  let n ← (name.drop 1).toNat?
  guard (memberName n = name)
  return n

def action (ts : Tokens) : Option (Action × Tokens) := do
  if let some (k,call,ts) := storage ts then return (.store k call,ts)
  if let some rest := consume "for (size_t" ts then
    let .name i :: .symbol "=" :: .number count :: ts := rest | none
    let ts ← consume (";" ++ i ++ "-- > 0;) {") ts
    let .name callee :: ts := ts | none
    let .name base :: ts ← consume "(&(" ts | none
    guard (i != base)
    let rest ← consume ("->data[" ++ i ++ "])); }") ts
    return (.reverse base count callee,rest)
  let (call,ts) ← Destructors.call ts
  let ⟨.field (.deref (.name base)) label,true⟩ := call.arg | none
  return (.field base (← position label) call.target,ts)

abbrev Function := Destructors.Function Action
def destructor := Destructors.fromTokens action

end Vive.C.Resources
