-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Capacity.Model
import Vive.Core.Reference.Library.WordVector.Insert.Buffer

/-! An insert checks the index before growth. Both insert and push use
    the same independent capacity model and retain the original owner
    if a request refuses. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Insert
open Adapter

inductive Operation where | push | insert
  deriving DecidableEq

def Operation.all : List Operation := [.push,.insert]
def Operation.name : Operation → String | .push => "push" | .insert => "insert"
def Operation.arity : Operation → Arity | .push => .one | .insert => .two
def Operation.index (r : Request) : Operation → Nat | .push => r.vec.len | .insert => r.a.toNat
def Operation.value (r : Request) : Operation → UInt64 | .push => r.a | .insert => r.b

abbrev room := Capacity.Operation.room.result
def Operation.done (q : Operation) (r : Request) := (room r).vec.insert (q.index r) (q.value r)
def Operation.result (q : Operation) (r : Request) :=
  if q.index r ≤ r.vec.len then
    if (room r).ok then {room r with vec := q.done r} else room r
  else Capacity.stay r false

def Operation.distance (q : Operation) (r : Request) := r.vec.len - q.index r

def Operation.spec (q : Operation) (r : Request) :=
  let o := q.result r
  r.call q.arity (some o.vec) o.ok 0 o.mem (q.distance r)

abbrev Certificate (p : Checked) (proc : CheckedProc) (q : Operation) := Mutation q.arity q.spec p proc

variable {q : Operation} {r : Request}

theorem same (r : Request) : (room r).vec.items = r.vec.items := (Capacity.Operation.room.preserves r).items
theorem size (r : Request) : (room r).vec.len = r.vec.len := congrArg Array.size (same r)
theorem spare (ok : (room r).ok) : (room r).vec.len < (room r).vec.cap := by
  rw [size]; exact Capacity.roomy ok

theorem Operation.refused (h : (q.result r).ok = false) :
    (q.result r).vec = r.vec ∧ (q.result r).mem.held = r.mem.held := by
  unfold result at *
  split
  · rename_i at_
    cases e : (room r).ok
    · exact (Capacity.Operation.room.preserves r).refusal e
    · simp [at_,e] at h
  · exact ⟨rfl,rfl⟩

theorem Operation.added (h : (q.result r).ok) :
    let vec := (q.result r).vec
    vec.Valid ∧ q.index r ≤ r.vec.len ∧ vec.len = r.vec.len+1 ∧
    vec.items.toList = r.vec.items.toList.take (q.index r) ++ q.value r :: r.vec.items.toList.drop (q.index r) := by
  unfold result at *
  split
  · rename_i at_
    cases e : (room r).ok
    · simp [at_,e] at h
    · change (q.done r).Valid ∧ _
      exact ⟨(Capacity.Operation.room.preserves r).valid.insert (spare e) _ _,at_,
        by simp [done,size],by simp [done,Buffer.inserted,same]⟩
  · rename_i bad; simp [bad,Capacity.stay] at h

theorem pushed (r : Request) : Operation.push.done r = (room r).vec.push r.a := by
  unfold Operation.done Operation.index Operation.value
  rw [←size r]
  exact Buffer.insert_end ..

end Insert

end Vive.Core.Reference.Library.WordVector
