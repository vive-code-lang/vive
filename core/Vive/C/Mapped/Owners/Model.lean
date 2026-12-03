-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Init

/-! Private word allocations. A non-null pointer names a fresh object
for the duration of its allocation. Every nonempty helper request counts as an attempt. Each call to
the allocator hook records its flavor, word count and returned identity. The null data pointer
of an empty owner needs no allocation. A release frees the data
pointer and clears both members of the owner descriptor. -/
namespace Vive.C.Mapped.Owners

inductive Flavor where
  | zeroed | overwrite
  deriving DecidableEq, Repr, Inhabited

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
  | allocate (flavor : Flavor) (words : Nat) (returned : Option Nat)
  | free (pointer : Option Nat)
  deriving DecidableEq, Repr, Inhabited

structure Ledger where
  attempts : Nat := 0
  created : Nat := 0
  released : Array Nat := #[]
  held : Nat := 0
  events : Array Event := #[]
  deriving DecidableEq, Repr, Inhabited

abbrev Allocator := Ledger → Flavor → Nat → Bool

def limit : Nat := (2^64-1)/8

def oversize (l : Ledger) := {l with attempts := l.attempts+1}

def ask (alloc : Allocator) (l : Ledger) (kind : Flavor) (n : Nat) : Bool × Ledger :=
  if n = 0 then (true,l) else
    let ok := alloc l kind n
    let pointer := if ok then some l.created else none
    (ok,{l with attempts := l.attempts+1, events := l.events.push (.allocate kind n pointer)})

def issue (l : Ledger) (n : Nat) : Ledger := {l with created := l.created+1,held := l.held+n}

def allocate (alloc : Allocator) (l : Ledger) (kind : Flavor) (n : UInt64) : Option Buffer × Ledger :=
  if limit < n.toNat then (none,oversize l) else
    let (ok,after_) := ask alloc l kind n.toNat
    if ok then (some (fresh kind after_.created n.toNat), issue after_ n.toNat) else (none,after_)

def free (l : Ledger) (b : Buffer) : Ledger :=
  {l with
    released := b.id.elim l.released l.released.push
    held := l.held-b.data.size
    events := l.events.push (.free b.pointer)}

structure Helpers where
  new : Allocator → Ledger → Flavor → UInt64 → Option (Option Buffer × Ledger)
  drop : Ledger → Buffer → Option (Buffer × Ledger)

def Helpers.specified : Helpers :=
  ⟨fun alloc l k n => some (allocate alloc l k n),fun l b => some (.empty,free l b)⟩

end Vive.C.Mapped.Owners
