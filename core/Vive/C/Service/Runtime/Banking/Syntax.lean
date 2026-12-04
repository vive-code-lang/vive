-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Banks

/-!
# Bank counter and pair claims in the service runtime

The shared counter uses relaxed atomic fetch-and-add. Each pair
claim locks the same static mutex, optionally reserves a range,
stores its base and clears the pending count. Its local result is
read under the mutex.
-/
namespace Vive.C.Service.Runtime.Banking

open Banks (Pair)

structure Counter where
  base : Nat
  shift : Nat
  deriving DecidableEq, Repr

def Counter.initial (c : Counter) := c.base.toUInt64 <<< c.shift.toUInt64

def fetchAdd (old : UInt64) (n : Nat) := (old,old + n.toUInt64)

inductive Member where
  | pending | first
  deriving DecidableEq, Repr

def Member.get (p : Pair) : Member → Nat
  | .pending => p.pending
  | .first => p.first.toNat

def Member.set (p : Pair) (n : Nat) : Member → Pair
  | .pending => {p with pending := n%2^64}
  | .first => {p with first := n.toUInt64}

structure Claim where
  test : Member
  destination : Member
  count : Member
  clear : Member
  cleared : Nat
  reply : Member
  deriving DecidableEq, Repr

def Claim.standard : Claim := ⟨.pending,.first,.pending,.pending,0,.first⟩

structure Reply where
  value : UInt64
  pair : Pair
  next : UInt64
  deriving DecidableEq, Repr

def Claim.run (c : Claim) (p : Pair) (next : UInt64) : Reply :=
  let (pair,after) := if c.test.get p = 0 then (p,next) else
    let (base,after) := fetchAdd next (c.count.get p)
    let stored := c.destination.set p base.toNat
    (c.clear.set stored c.cleared,after)
  ⟨(c.reply.get pair).toUInt64,pair,after⟩

structure Initializer where
  start : Nat
  deriving DecidableEq, Repr

def Initializer.init (c : Initializer) (base : UInt64) (rows : List Row) :=
  rows.zipIdx.map fun (row,i) => if c.start ≤ i then {row with bank := base+i.toUInt64} else row

structure Kernel where
  counter : Counter
  claim : Claim
  init : Initializer
  deriving DecidableEq, Repr

def Kernel.standard : Kernel := ⟨⟨1,63⟩,.standard,⟨0⟩⟩

end Vive.C.Service.Runtime.Banking
