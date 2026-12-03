-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Erase.Model
import Vive.Core.Reference.Library.WordVector.Cursor.Primitive

/-! The symbolic removal path keeps the extracted word live while
    closing the cursor over the remaining suffix. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Erase
open Adapter

inductive Mark where | index | len | item
  deriving DecidableEq
inductive State where | original | started | skipped | finished
  deriving DecidableEq
abbrev Frame := Template Mark State
abbrev Slot := Symbol Mark State
def reg (k : Mark) : Slot := .word (.ref k)
def lit (n : UInt64) : Slot := .word (.lit n)

def eligible (r : Request) := decide (r.a.toNat < r.vec.len)
abbrev Input := Sample eligible
def rest (r : Request) := r.vec.tail (r.a.toNat+1)
def kept (r : Request) := r.vec.front r.a.toNat
def updated (q : Operation) (r : Request) :=
  if q = .remove then r.vec.erase r.a.toNat else r.vec.front (q.pos r).toNat

def env (q : Operation) (x : Input s) : Env Mark State where
  scalar
    | .index => x.val.a | .len => x.val.vec.len.toUInt64 | .item => x.val.vec.get x.val.a.toNat
  object
    | .original => x.val.vec.owner
    | .started => Cursor.start x.val.vec x.val.a.toNat
    | .skipped => Cursor.live (kept x.val) 1 (rest x.val)
    | .finished => (updated q x.val).owner
  policy := x.val.policy
  memory _ := x.val.mem
  units := q.units x.val

private def fields (q : Operation) (v t o : Slot) := q.arity.frame v (reg .index) (reg .index) t o
def pattern (q : Operation) (s : Bool) : Pattern Mark State where
  args := fields q (.object .original) .vacant .vacant
  ok := true
  out :=
    let ok := q ≠ .remove ∨ s = true
    fields q (.object (if ok then .finished else .original)) (lit (if ok then 0 else 1))
      (if q = .remove ∧ s then reg .item else lit 0)

theorem meaning (q : Operation) (s : Bool) (x : Input s) : (pattern q s).eval (env q x) = q.spec x.val := by
  have e : (x.val.a.toNat < x.val.vec.len) ↔ s := by
    have h : decide (x.val.a.toNat < x.val.vec.len) = s := x.property
    exact ⟨fun a => h.symm.trans (decide_eq_true a),fun b => of_decide_eq_true (h.trans b)⟩
  simp only [Operation.spec,Operation.updated,Operation.ok,Operation.observe,e]
  cases q <;> cases s <;> rfl

end Erase

end Vive.Core.Reference.Library.WordVector
