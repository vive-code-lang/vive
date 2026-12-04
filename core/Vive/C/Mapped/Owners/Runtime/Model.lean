-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Owners.Model
import Vive.C.Copying.Model
import Vive.C.Scalar.Header

/-! Stages of the C owner helpers. The size check and optional
allocation precede the single descriptor store. A valid data pointer
names the contents issued by its allocation. The release program
operates on a freshly created descriptor with zero bank metadata. -/
namespace Vive.C.Mapped.Owners.Runtime

open Scalar (Expr Lookup)

structure Request where
  flavor : Flavor
  count : Expr
  width : Expr
  deriving Repr, DecidableEq

structure Acquire where
  tooLarge : Expr
  nonempty : Expr
  overwrite : Expr
  yes : Request
  no : Request
  failed : Expr
  length : Expr
  deriving Repr, DecidableEq

structure Supply where
  nonempty : Expr
  tooLarge : Expr
  bytes : Expr
  failed : Expr
  length : Expr
  deriving Repr, DecidableEq

inductive Action where
  | receipt | free | clearPointer | clearLength
  deriving Repr, DecidableEq

structure Library where
  index : Expr
  supply : Supply
  copying : Copying.Library
  acquire : Acquire
  zeroed : Bool
  overwrite : Bool
  observe : Bool
  release : List Action
  deriving Repr, DecidableEq

def input (n : UInt64) (overwritten present : Bool) : Lookup :=
  Scalar.Header.environment [("words",⟨.u64,n.toNat⟩),("overwritten",Scalar.truth overwritten),("data",Scalar.truth present)]

def flag (get : Lookup) (e : Expr) := (e.eval get).map (fun v => v.val != 0)
def unsigned (get : Lookup) (e : Expr) := (e.eval get).map (fun v => v.val.toNat)

abbrev Outcome := Option Buffer × Ledger

def Request.perform (call : Request) (alloc : Allocator) (l : Ledger) (get : Lookup) : Option Outcome := do
  let n ← unsigned get call.count
  let width ← unsigned get call.width
  guard (n ≠ 0 ∧ width = 8 ∧ n ≤ limit)
  let (ok,l) := ask alloc l call.flavor n
  return (if ok then some (fresh call.flavor l.created n) else none,l)

def Acquire.perform (a : Acquire) (alloc : Allocator) (l : Ledger) (get : Lookup) : Option Outcome := do
  if !(← flag get a.nonempty) then return (none,l)
  let call := if ← flag get a.overwrite then a.yes else a.no
  call.perform alloc l get

def publish (l : Ledger) (kind : Flavor) (len : Nat) (data : Option Buffer) : Option Outcome :=
  let b := data.getD (fresh kind l.created 0)
  if b.data.size = len then some (some b,issue l len) else none

def Acquire.run (a : Acquire) (alloc : Allocator) (l : Ledger) (kind : Flavor) (overwrite : Bool) (n : UInt64) :
    Option Outcome := do
  let get := input n overwrite false
  if ← flag get a.tooLarge then return (none,oversize l)
  let (data,book) ← a.perform alloc l get
  let get := input n overwrite data.isSome
  if ← flag get a.failed then return (none,book)
  publish book kind (← unsigned get a.length) data

def inputs (n : UInt64) (present : Bool) : Lookup :=
  Scalar.Header.environment [("count",⟨.u64,n.toNat⟩),("data",Scalar.truth present)]

def Supply.run (h : Supply) (copying : Copying.Library) (alloc : Allocator) (l : Ledger)
    (n : UInt64) (xs : Array UInt64) : Option Outcome := do
  let get := inputs n false
  if !(← flag get h.nonempty) then publish l .overwrite (← unsigned get h.length) none
  else
    if ← flag get h.tooLarge then return (none,oversize l)
    let bytes ← unsigned get h.bytes
    guard (bytes = n.toNat*8)
    let (ok,book) := ask alloc l .copy n.toNat
    let get := inputs n ok
    if ← flag get h.failed then return (none,book)
    guard ok
    guard (n.toNat ≤ xs.size)
    let data := copying.words (2^64-1) (xs.extract 0 n.toNat)
    publish book .overwrite (← unsigned get h.length) (some ⟨some book.created,data⟩)

structure Descriptor where
  pointer : Option Nat
  count : Nat
  freed : Bool
  ledger : Ledger

def Action.execute (b : Buffer) (d : Descriptor) : Action → Option Descriptor
  | .receipt => some d
  | .free =>
    if d.pointer = b.pointer ∧ d.freed = false then
      some {d with freed := true,ledger := Owners.free d.ledger b}
    else none
  | .clearPointer => some {d with pointer := none}
  | .clearLength => some {d with count := 0}

def drop (actions : List Action) (l : Ledger) (b : Buffer) : Option (Buffer × Ledger) := do
  let d ← actions.foldlM (Action.execute b) ⟨b.pointer,b.data.size,false,l⟩
  guard (d.freed && d.pointer.isNone && d.count == 0)
  return (.empty,d.ledger)

def Library.select (l : Library) : Flavor → Bool
  | .zeroed => l.zeroed
  | .overwrite => l.overwrite

def Library.link (l : Library) : Helpers :=
  ⟨fun alloc book kind n => l.acquire.run alloc book kind (l.select kind) n,l.supply.run l.copying,drop l.release,.specified⟩

end Vive.C.Mapped.Owners.Runtime
