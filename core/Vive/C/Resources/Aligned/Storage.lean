-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Aligned.Results
import Vive.C.Resources.Aligned.Endpoint

/-! Parse the two host-owned finalizers. Each tests the allocation
pointer before giving the original capacity, type stride and
alignment to the selected table. Sparse stores add one metadata
byte per reserved element. -/
namespace Vive.C.Resources.Aligned

open Scalar.Header (functionTokens consume complete)
open Scalar (Tokens)

def Container.extra : Container → UInt64
  | .buffer => 0
  | .slots => 1

def Container.param : Container → String
  | .buffer => "buf"
  | .slots => "slots"

def Container.symbol : Container → String
  | .buffer => "vv_host_buffer_free"
  | .slots => "vv_host_slots_free"

private def width : Tokens → Option (UInt64 × Tokens)
  | .name "stride" :: rest => some (0,rest)
  | .symbol "(" :: .name "stride" :: .symbol "+" :: .number value :: .symbol ")" :: rest =>
    if value < 2^64 then some (value.toUInt64,rest) else none
  | _ => none

def method (text : String) (k : Container) : Option UInt64 := do
  let p := k.param
  let args := k.kind.cType ++ " *" ++ p ++ ", size_t stride, size_t alignment, vv_storage_allocator allocator"
  let ts ← functionTokens text k.symbol args "void"
  let ts ← consume ("if (" ++ p ++ "->data) allocator.deallocate(" ++ p ++ "->data, " ++ p ++ "->cap *") ts
  let (offset,ts) ← width ts
  let ts ← consume (", alignment); " ++ p ++ "->data = NULL;") ts
  let ts ← if k = .slots then consume "slots->used = NULL;" ts else some ts
  complete (p ++ "->len = " ++ p ++ "->cap = 0; }") ts
  return offset

structure Runtime (text : String) : Type where
  allocator : checked text
  endpoint : ∀ k, method text k = some k.extra

def inspect? (text : String) : Option (Runtime text) :=
  if h : checked text ∧ method text .buffer = some 0 ∧ method text .slots = some 1 then
    some ⟨h.1,fun k => by
      cases k with
      | buffer => exact h.2.1
      | slots => exact h.2.2⟩
  else none

structure Geometry where
  stride : UInt64
  alignment : UInt64
  maxAlign : UInt64
  deriving DecidableEq,Repr

def extent (k : Container) (g : Geometry) (a : Allocation) :=
  a.capacity*(g.stride.toNat+k.extra.toNat)

def argument (g : Geometry) (a : Allocation) (more : UInt64) := a.capacity.toUInt64*(g.stride+more)

structure Receipt where
  data : Address
  bytes : UInt64
  alignment : UInt64
  base : Address
  deriving DecidableEq,Repr

def call (program : Program) (more : UInt64) (g : Geometry) (m : Pointers) (a : Allocation) : Option (Option Receipt) := do
  let some data := a.pointer | return none
  let bytes := argument g a more
  let base ← program.deallocate.run g.maxAlign bytes g.alignment m data.toUInt64
  return some ⟨data.toUInt64,bytes,g.alignment,base⟩

def release (text : String) (k : Container) (g : Geometry) (m : Pointers) (a : Allocation) := do
  let f ← parse text
  call f (← method text k) g m a

def clear (text : String) (k : Container) : Retire := fun s =>
  (method text k).map fun _ => (s.cleared,s.allocation)

theorem Runtime.clears (h : Runtime text) : clear text k = retire := by
  funext s
  simp [clear,h.endpoint,retire]

end Vive.C.Resources.Aligned
