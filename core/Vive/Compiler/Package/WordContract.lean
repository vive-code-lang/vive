-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.FromToJson

/-! A guarded word interval shared by Surface lowering, Core admission
    and host calls. An inactive constructor imposes no constraint. -/
namespace Vive.Compiler.Package
open Lean

structure WordContract where
  «when» : String
  slot : Nat
  low : Nat
  high : Nat
  wraps : Bool
  guards : List (Nat × Nat)
  deriving ToJson, FromJson

structure CallContract where
  name : String
  site : String
  ranges : List WordContract
  split : Bool
  spawn : Bool
  deriving FromJson

def WordContract.contains (r : WordContract) (lo hi : Nat) :=
  if r.wraps then hi ≤ r.high || r.low ≤ lo else r.low ≤ lo && hi ≤ r.high

def WordContract.accepts (r : WordContract) (words : Array (Option UInt64)) : Bool := Id.run do
  for (i,tag) in r.guards do
    if words[i]?.join != some tag.toUInt64 then return true
  let some value := words[r.slot]?.join | return false
  return r.contains value.toNat value.toNat

end Vive.Compiler.Package
