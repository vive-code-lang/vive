-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Invocation
import Vive.C.Scalar.Worker.Body

/-!
# Addresses of live C objects

An address is the ordinal of a scalar object in a stack arena. A
frame allocates one position per declaration after the caller's
limit. A pointer formal uses its actual object's address directly,
leaving its reserved position empty. Value formals and automatic
locals use their own positions. Returning ends the lifetime of the
new objects. Later calls can reuse their positions.
-/
namespace Vive.C.Scalar.Shared

structure Frame where
  limit : Nat
  slot : Nat → Nat

def Frame.root (size : Nat) : Frame := ⟨size,id⟩
def Frame.resolve (f : Frame) (addr : Address) : Address := f.slot ∘ addr
def Frame.view (f : Frame) (heap : Store) : Store := heap ∘ f.slot

/-- Address passed as a pointer at argument position `i`. -/
def borrowed (site : Invocation) (addr : Address) (i : Nat) : Option Nat := do
  let arg ← site.args[i]?
  if arg.pointer then some (addr arg.place) else none

def Frame.nest (parent : Frame) (site : Invocation) (addr : Address) (size : Nat) : Frame where
  limit := parent.limit + size
  slot i := (borrowed site (parent.resolve addr) i).getD (parent.limit + i)

/-- Extend the live arena with the callee's automatic objects.
    All argument evaluations observe the calling state. -/
def Frame.allocate (parent : Frame) (site : Invocation) (addr : Address) (params : List Variable)
    (locals heap : Store) : Store := fun k =>
  if k < parent.limit then heap k
  else
    let i := k - parent.limit
    if i < params.length then
      if (borrowed site (parent.resolve addr) i).isSome then none
      else site.transferred params (parent.resolve addr) heap i
    else locals i

def Frame.acquire (parent : Frame) (site : Invocation) (addr : Address) (params : List Variable)
    (locals heap : Store) : Option Store :=
  if site.accepts params (parent.resolve addr) heap then
    some (parent.allocate site addr params locals heap)
  else none

def Frame.release (parent : Frame) (heap : Store) : Store :=
  fun k => if k < parent.limit then heap k else none

end Vive.C.Scalar.Shared
