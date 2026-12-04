-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Vectors.Model

/-! Private word allocations. A non-null pointer names a fresh object
for the duration of its allocation. Every nonempty helper request
counts as an attempt. Each physical allocation records the hook,
word count and returned identity. Empty owners use a null pointer.
Release frees the pointer and clears both descriptor members. -/
namespace Vive.C.Mapped.Owners

inductive Flavor where
  | zeroed | overwrite
  deriving DecidableEq, Repr, Inhabited

inductive Hook where
  | prepare (flavor : Flavor)
  | copy
  | reallocate
  deriving DecidableEq, Repr, Inhabited

instance : Coe Flavor Hook := ⟨Hook.prepare⟩
abbrev Hook.zeroed := prepare .zeroed
abbrev Hook.overwrite := prepare .overwrite

abbrev Data := Array (Option UInt64)

structure Buffer where
  id : Option Nat
  data : Data
  deriving DecidableEq, Repr, Inhabited

def Buffer.empty : Buffer := ⟨none,#[]⟩
def Buffer.pointer (b : Buffer) := if b.data.isEmpty then none else b.id

def fresh (flavor : Flavor) (id words : Nat) : Buffer :=
  ⟨some id,Array.replicate words (if flavor = .zeroed then some 0 else none)⟩

inductive Event where
  | allocate (hook : Hook) (words : Nat) (returned : Option Nat)
  | resize (request : Resources.Growth.Request)
  | free (pointer : Option Nat)
  deriving DecidableEq, Repr, Inhabited

structure Ledger where
  attempts : Nat := 0
  created : Nat := 0
  released : Array Nat := #[]
  held : Nat := 0
  events : Array Event := #[]
  deriving DecidableEq, Repr, Inhabited

abbrev Allocator := Ledger → Hook → Nat → Bool

def limit : Nat := (2^64-1)/8

def oversize (l : Ledger) := {l with attempts := l.attempts+1}

def ask (alloc : Allocator) (l : Ledger) (kind : Hook) (n : Nat) : Bool × Ledger :=
  if n = 0 then (true,l) else
    let ok := alloc l kind n
    let pointer := if ok then some l.created else none
    (ok,{l with attempts := l.attempts+1, events := l.events.push (.allocate kind n pointer)})

def issue (l : Ledger) (n : Nat) : Ledger := {l with created := l.created+1,held := l.held+n}

def create (alloc : Allocator) (l : Ledger) (kind : Hook) (n : UInt64) (build : Nat → Buffer) : Option Buffer × Ledger :=
  if limit < n.toNat then (none,oversize l) else
    let (ok,after_) := ask alloc l kind n.toNat
    if ok then (some (build after_.created),issue after_ n.toNat) else (none,after_)

def allocate (alloc : Allocator) (l : Ledger) (kind : Flavor) (n : UInt64) :=
  create alloc l kind n (fresh kind · n.toNat)

def supplied (xs : Array UInt64) (id : Nat) : Buffer := ⟨some id,xs.map some⟩

def fromWords (alloc : Allocator) (l : Ledger) (n : UInt64) (xs : Array UInt64) :=
  let out := create alloc l .copy n (supplied (xs.extract 0 n.toNat))
  if out.1.isSome && xs.size < n.toNat then none else some out

theorem from_exact (size : xs.size = n.toNat) : fromWords alloc l n xs = some (create alloc l .copy n (supplied xs)) := by
  simp [fromWords,←size]

def free (l : Ledger) (b : Buffer) : Ledger :=
  {l with
    released := b.id.elim l.released l.released.push
    held := l.held-b.data.size
    events := l.events.push (.free b.pointer)}

structure Helpers where
  new : Allocator → Ledger → Flavor → UInt64 → Option (Option Buffer × Ledger)
  from_ : Allocator → Ledger → UInt64 → Array UInt64 → Option (Option Buffer × Ledger)
  drop : Ledger → Buffer → Option (Buffer × Ledger)
  vector : Vectors.Library

def Helpers.specified : Helpers :=
  ⟨fun alloc l k n => some (allocate alloc l k n),fromWords,fun l b => some (.empty,free l b),.specified⟩

end Vive.C.Mapped.Owners
