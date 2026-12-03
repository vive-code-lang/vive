-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Insert.Model

/-! The entry, post-growth and final owners remain distinct symbolic
    slots. Allocation history changes only after a valid index check. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Insert
open Adapter

inductive Mark where | first | second | len
  deriving DecidableEq
inductive State where | original | grown | done
  deriving DecidableEq
abbrev Frame := Template Mark State
abbrev Slot := Symbol Mark State
def reg (k : Mark) : Slot := .word (.ref k)
def lit (n : UInt64) : Slot := .word (.lit n)

structure Label where
  at_ : Bool
  ok : Bool
  deriving DecidableEq

def label (r : Request) : Label := ⟨decide (r.a.toNat ≤ r.vec.len),(room r).ok⟩
def Label.valid (s : Label) (q : Operation) := decide (q = .push) || s.at_

abbrev Input := Sample label
variable {s : Label}

theorem Input.index (x : Input s) : decide (x.val.a.toNat ≤ x.val.vec.len) = s.at_ := congrArg Label.at_ x.property
theorem Input.ok (x : Input s) : (room x.val).ok = s.ok := congrArg Label.ok x.property

def env (q : Operation) (x : Input s) : Env Mark State where
  scalar
    | .first => x.val.a | .second => x.val.b | .len => x.val.vec.len.toUInt64
  object
    | .original => x.val.vec.owner
    | .grown => (room x.val).vec.owner
    | .done => (q.done x.val).owner
  policy := x.val.policy
  memory i := if i = 0 then x.val.mem else (room x.val).mem
  units := q.distance x.val

private def fields (q : Operation) (v t o : Slot) := q.arity.frame v (reg .first) (reg .second) t o
def pattern (q : Operation) (s : Label) : Pattern Mark State where
  args := fields q (.object .original) .vacant .vacant
  ok := true
  out :=
    let v := if s.valid q then if s.ok then State.done else State.grown else State.original
    fields q (.object v) (lit (if s.valid q && s.ok then 0 else 1)) (lit 0)
  final := if s.valid q then 1 else 0

private theorem at_ (x : Input s) (q : Operation) : q.index x.val ≤ x.val.vec.len ↔ s.valid q := by
  cases q <;> simp [Operation.index,Label.valid,←x.index]

theorem meaning (q : Operation) (s : Label) (x : Input s) : (pattern q s).eval (env q x) = q.spec x.val := by
  unfold Operation.spec Operation.result pattern
  simp only [at_ x q,x.ok]
  cases h : s.valid q
  · cases q <;> rfl
  · cases e : s.ok <;> simp only [Bool.false_eq_true,↓reduceIte,x.ok,e] <;> cases q <;> rfl

end Insert

end Vive.Core.Reference.Library.WordVector
