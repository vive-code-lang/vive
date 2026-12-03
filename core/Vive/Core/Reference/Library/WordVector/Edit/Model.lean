-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Edit.Buffer
import Vive.Core.Reference.Library.WordVector.Mutate

/-! Allocation-free edits. Return the displaced word for replacement,
    pop and swap-remove, or a singleton for swap and release. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Edit
open Adapter

inductive Operation where
  | pop | replace | swap | swapRemove | release
  deriving DecidableEq, Repr

namespace Operation

def name : Operation → String
  | .pop => "pop" | .replace => "replace" | .swap => "swap" | .swapRemove => "swap_remove" | .release => "release"
def all := [pop,replace,swap,swapRemove,release]

def arity : Operation → Arity
  | .pop | .release => .zero
  | .swapRemove => .one
  | .replace | .swap => .two

def ok (r : Request) : Operation → Bool
  | .pop => decide (r.vec.len ≠ 0)
  | .replace | .swapRemove => decide (r.a.toNat < r.vec.len)
  | .swap => decide (r.a.toNat < r.vec.len ∧ r.b.toNat < r.vec.len)
  | .release => true

def update (r : Request) : Operation → Buffer
  | .pop => r.vec.pop
  | .replace => r.vec.replace r.a.toNat r.b
  | .swap => r.vec.swap r.a.toNat r.b.toNat
  | .swapRemove => r.vec.swapRemove r.a.toNat
  | .release => r.vec

def observed (r : Request) : Operation → UInt64
  | .pop => r.vec.back
  | .replace | .swapRemove => r.vec.get r.a.toNat
  | .swap | .release => 0

def owner (q : Operation) (r : Request) :=
  if q = .release then none else some (if q.ok r then q.update r else r.vec)
def value (q : Operation) (r : Request) := if q.ok r then q.observed r else 0
def memory (q : Operation) (r : Request) := if q = .release then r.vec.disposed r.mem else r.mem
def output (q : Operation) (r : Request) := r.output q.arity (q.owner r) (q.ok r) (q.value r)
def spec (q : Operation) (r : Request) := r.call q.arity (q.owner r) (q.ok r) (q.value r) (q.memory r) r.vec.len

theorem updated (q : Operation) (r : Request) : (q.update r).Valid ∧ (q.update r).cap = r.vec.cap := by
  cases q
  case pop => exact ⟨r.valid.pop,rfl⟩
  case replace => exact ⟨r.valid.replace ..,rfl⟩
  case swap => exact ⟨r.valid.swap ..,rfl⟩
  case swapRemove => exact ⟨(r.valid.swap ..).pop,rfl⟩
  case release => exact ⟨r.valid,rfl⟩

theorem rejected (q : Operation) (r : Request) (no : q.ok r = false) :
    q.owner r = some r.vec ∧ q.value r = 0 ∧ q.memory r = r.mem := by
  have keep : q ≠ .release := fun e => by rw [e] at no; contradiction
  simp [owner,value,memory,keep,no]
end Operation

abbrev Certificate (p : Checked) (proc : CheckedProc) (q : Operation) := Mutation q.arity q.spec p proc

theorem Certificate.edits (c : Certificate p proc q) (r : Request) :
    Returns p r.policy (c.worker.cost.bound r.vec.len) (Machine.frame proc (r.args q.arity)) r.mem true
      (q.output r) (q.memory r) := c.worker.executes r

end Edit

end Vive.Core.Reference.Library.WordVector
