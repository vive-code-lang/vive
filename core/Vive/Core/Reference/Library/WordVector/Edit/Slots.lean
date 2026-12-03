-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Edit.Model

/-! The symbolic slots track the original buffer, the intermediate
    last-element swap and the final edited owner. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Edit
open Adapter

inductive Mark where | first | second | len | last | old
  deriving DecidableEq
inductive State where | original | swapped | updated
  deriving DecidableEq

abbrev Slot := Symbol Mark State
abbrev Frame := Template Mark State
abbrev Input (q : Operation) (s : Bool) := Sample q.ok s

def reg (w : Mark) : Slot := .word (.ref w)
def lit (w : UInt64) : Slot := .word (.lit w)

def swapped (r : Request) := r.vec.swap r.a.toNat r.vec.last

def env {q : Operation} (x : Input q s) : Env Mark State where
  scalar
    | .first => x.val.a | .second => x.val.b
    | .len => x.val.vec.len.toUInt64 | .last => x.val.vec.last.toUInt64
    | .old => q.observed x.val
  object
    | .original => x.val.vec.owner
    | .swapped => (swapped x.val).owner
    | .updated => (q.update x.val).owner
  policy := x.val.policy
  memory i := if i = 0 then x.val.mem else x.val.vec.disposed x.val.mem
  units := x.val.vec.len

private def fields (q : Operation) (owner tag payload : Slot) : Frame :=
  q.arity.frame owner (reg .first) (reg .second) tag payload

private def owner (q : Operation) (s : Bool) : Slot :=
  if q = .release then .vacant else if s then .object .updated else .object .original

private def payload (q : Operation) (s : Bool) :=
  if q = .release ∨ q = .swap ∨ s = false then lit 0 else reg .old

def pattern (q : Operation) (s : Bool) : Pattern Mark State where
  args := fields q (.object .original) .vacant .vacant
  ok := true
  out := fields q (owner q s) (lit (if q = .release ∨ s = true then 0 else 1)) (payload q s)
  final := if q = .release then 1 else 0

theorem meaning (q : Operation) (s : Bool) (x : Input q s) : (pattern q s).eval (env x) = q.spec x.val := by
  have ok : q.ok x.val = s := x.property
  by_cases consumed : q = .release
  · subst q; rfl
  unfold Operation.spec Operation.owner Operation.value
  rw [ok]
  cases q <;> cases s <;> first | contradiction | rfl

end Edit

end Vive.Core.Reference.Library.WordVector
