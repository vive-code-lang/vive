-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Switch
import Vive.C.Resources.Aligned.Endpoint

/-! Destructors call a named helper on a member address or
iterate over a fixed array in descending order. Retain the raw
selectors and helper names for type-directed resolution. -/
namespace Vive.C.Resources

open Scalar (Tokens)
open Scalar.Header (consume)

inductive Action where
  | runs (visit : Call)
  | object (op : Aligned.Endpoint)
  | cell (call : Option Call)
  | walk (name : String) (selector : Nat) (base : String)
  | field (invoke : FieldCall)
  | nullable (path : Path) (tag : Nat) (calls : List FieldCall)
  | cases (arms : List Arm)
  | store (kind : Kind) (visit : Option Call)
  | reverse (base : String) (count : Nat) (callee : String)
  deriving Repr,DecidableEq

def action (ts : Tokens) : Option (Action × Tokens) := do
  if let .name fn :: .symbol "(" :: .number which :: .symbol "," :: .name base ::
      .symbol ")" :: .symbol ";" :: rest := ts then return (.walk fn which base,rest)
  if let some (call,tail) := cell ts then return (.cell call,tail)
  if let some (path,tag,calls,rest) := nullableSwitch ts then return (.nullable path tag calls,rest)
  if let some (arms,tail) := switch_ ts then return (.cases arms,tail)
  if let some (k,call,ts) := storage ts then return (.store k call,ts)
  if let some (call,tail) := runsLoop ts then return (.runs call,tail)
  if let some (op,tail) := Aligned.endpoint ts then return (.object op,tail)
  if let some rest := consume "for (size_t" ts then
    let .name i :: .symbol "=" :: .number count :: ts := rest | none
    let ts ← consume (";" ++ i ++ "-- > 0;) {") ts
    let .name callee :: ts := ts | none
    let .name base :: ts ← consume "(&(" ts | none
    guard (i != base)
    let rest ← consume ("->data[" ++ i ++ "])); }") ts
    return (.reverse base count callee,rest)
  let (invoke,ts) ← callField ts
  return (.field invoke,ts)

abbrev Function := Destructors.Function Action
def destructor := Destructors.fromTokens action

end Vive.C.Resources
