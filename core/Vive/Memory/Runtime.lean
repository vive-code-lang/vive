-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Memory.Check

/-! Model raw memory events and their interleavings. Each step
checks the address against the supplied allocation sizes. -/

namespace Vive.Memory

/-- Reads and writes in the raw machine operate on absolute addresses. -/
abbrev Store := Address → Nat

def Event.perform (e : Event) (mem : Store) : Store × Nat :=
  match e.action with
  | .load => (mem, mem e.addr)
  | .store v => (fun a => if a = e.addr then v else mem a, v)

def step? (sizes : Layout) (mem : Store) (e : Event) : Option (Store × Nat) := do
  let size ← sizes[e.addr.1]?
  if e.addr.2 < size then some (e.perform mem) else none

def run? (sizes : Layout) (mem : Store) : List Event → Option Store
  | [] => some mem
  | e :: tail => do
    let (next, _) ← step? sizes mem e
    run? sizes next tail

/-- A scheduler chooses which branch to step while preserving each branch's order. -/
inductive Interleave {α : Type} : List α → List α → List α → Prop where
  | nil : Interleave [] [] []
  | left : Interleave xs ys zs → Interleave (x :: xs) ys (x :: zs)
  | right : Interleave xs ys zs → Interleave xs (y :: ys) (y :: zs)

/-- The parent of a fork contributes no operations until both children join. This
relation is defined for raw programs whether or not the checker accepts them. -/
inductive Trace : Program → Loan → List Event → Prop where
  | skip : Trace .skip l []
  | access : Trace (.access op) l [op.erase l]
  | seq : Trace p l xs → Trace q l ys → Trace (.seq p q) l (xs ++ ys)
  | fork : Trace p a xs → Trace q b ys → Interleave xs ys zs → Trace (.fork a p b q) l zs

/-- Read a word at an index relative to the start of a span. -/
def Span.readAt (s : Span) (m : Store) (i : Nat) : Option Nat :=
  if i < s.len then some (m (s.addr i)) else none

end Vive.Memory
