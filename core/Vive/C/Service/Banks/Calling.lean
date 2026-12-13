-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Banks

/-!
# Emitted worker arguments and range claims

A bank pointer vector may be expressed as an existing contiguous span, an
explicit array, or NULL. At a fork, the worker either enters directly,
claims the descriptor before an ordinary call, or passes a claimed range
to the reserved worker entry.
-/
namespace Vive.C.Service.Banks.Calling

inductive Pointers where
  | null
  | span (start count : Nat)
  | vector (ids : List Nat)
  deriving DecidableEq, Repr

def Pointers.indices : Pointers → List Nat
  | .null => []
  | .span start count => List.range' start count
  | .vector ids => ids

def Pointers.render : Pointers → String
  | .null => "NULL"
  | .span start _ => if start == 0 then "banks" else s!"(banks + {start})"
  | .vector ids => "(struct vive_row *[]){" ++ String.intercalate ", " (ids.map fun i => s!"banks[{i}]") ++ "}"

inductive Start where
  | direct
  | claim
  | reserved (offset : Option Nat)
  deriving DecidableEq, Repr

def Start.choose (l r : Nat) (right : Bool) : Start :=
  if l+r == 0 then .direct
  else if (if right then r else l) == 0 then .claim
  else .reserved (if right then some l else none)

def Start.render (entry : Start) (pair symbol : String) (args : List String) : String :=
  let invoke := fun target params => target ++ "(" ++ String.intercalate ", " params ++ ")"
  let read := "vv_rt_pair_first(&" ++ pair ++ ")"
  match entry with
  | .direct => invoke symbol args
  | .claim => "(" ++ read ++ ", " ++ invoke symbol args ++ ")"
  | .reserved offset =>
    let first := offset.elim read fun i => read ++ " + " ++ toString i
    invoke (symbol ++ "_reserved") (first :: args)

def Start.run (entry : Start) (args : Table) (count : Nat) (shared : Pair) (next : UInt64) :
    Table × Pair × UInt64 :=
  match entry with
  | .direct =>
    let (rows,after) := enter args count next
    (rows,shared,after)
  | .claim =>
    let (pair,after) := shared.claim next
    let (rows,last) := enter args count after
    (rows,pair,last)
  | .reserved offset =>
    let (pair,after) := shared.claim next
    (args ++ initial (pair.first + (offset.getD 0).toUInt64) count,pair,after)

/-- The function `during` describes any change to the global counter
    between the locked entries, for instance by recursive worker calls. -/
def race (left right : Table) (l r : Nat) (next : UInt64) (during : UInt64 → UInt64)
    (rightFirst : Bool) : Table × Table × UInt64 :=
  let lhs := (Start.choose l r false).run left l
  let rhs := (Start.choose l r true).run right r
  let pending := Pair.mk (l+r) 0
  if rightFirst then
    let (rs,claimed,mid) := rhs pending next
    let (ls,_,last) := lhs claimed (during mid)
    (ls,rs,last)
  else
    let (ls,claimed,mid) := lhs pending next
    let (rs,_,last) := rhs claimed (during mid)
    (ls,rs,last)

/-- The shared claim places both initial row ranges before any intervening
    reservation, regardless of which pthread enters first. -/
theorem race_eq (left right : Table) (l r : Nat) (next : UInt64) (during : UInt64 → UInt64)
    (rightFirst : Bool) :
    race left right l r next during rightFirst =
      let (ls,rs,last) := fork left right l r next
      (ls,rs,during last) := by
  cases rightFirst <;> cases l <;> cases r <;>
    simp [race,Start.choose,Start.run,Pair.claim,fork,enter,initial]

end Vive.C.Service.Banks.Calling
