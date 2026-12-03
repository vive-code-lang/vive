-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Hole.Travel
import Vive.Core.Reference.Library.WordDeque.Reserve.Grow
import Vive.Core.Reference.Library.Adapter.Structure

/-! A push opens an endpoint vacancy. Indexed insertion starts at
    the nearer end, moves the vacancy to the requested position,
    and publishes the item in logical sequence order. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Insert
open Adapter

inductive Operation where | push (side : Side) | insert
  deriving DecidableEq
def Operation.all : List Operation := [.push .front,.push .back,.insert]
theorem Operation.covers (q : Operation) : q ∈ Operation.all := by rcases q with (_ | _) | _ <;> decide
def Operation.name : Operation → String | .push s => "push_" ++ s.name | .insert => "insert"
def Operation.arity : Operation → Arity | .push _ => .one | .insert => .two
def Operation.index (r : Request) : Operation → Nat | .push s => r.deq.holeIndex s | .insert => r.a.toNat
def Operation.word (r : Request) : Operation → UInt64 | .push _ => r.a | .insert => r.b
def Operation.remaining (q : Operation) (r : Request) := r.deq.len-q.index r
def Operation.side (r : Request) : Operation → Side
  | .push s => s | .insert => if r.deq.len-r.a.toNat < r.a.toNat then .back else .front
def Operation.valid (q : Operation) (r : Request) := q.index r ≤ r.deq.len
instance (q : Operation) (r : Request) : Decidable (q.valid r) := inferInstanceAs (Decidable (_ ≤ _))
def Operation.units (q : Operation) (r : Request) := if q.side r = .front then q.index r else q.remaining r

abbrev current (r : Request) := (Reserve.room r).deq
def Operation.basis (q : Operation) (r : Request) := (current r).expand (q.side r)
def Operation.offset (q : Operation) (r : Request) := (q.basis r).pos (q.index r)
def Operation.output (q : Operation) (r : Request) := (q.basis r).insert (q.index r) (q.word r)
def Operation.result (q : Operation) (r : Request) : Reserve.Outcome :=
  if q.valid r then
    let o := Reserve.room r
    if o.ok then {o with deq := q.output r} else o
  else Reserve.stay r false
def Operation.accepted (q : Operation) (r : Request) := q.valid r ∧ (Reserve.room r).ok
theorem Operation.ok (q : Operation) (r : Request) : (q.result r).ok ↔ q.accepted r := by
  by_cases valid : q.valid r <;> by_cases room : (Reserve.room r).ok <;> simp [result,accepted,valid,room,Reserve.stay]
theorem Operation.published (q : Operation) (h : q.accepted r) : (q.result r).deq = q.output r := by
  simp [result,h.1,h.2]

theorem Operation.validated (q : Operation) (r : Request) : (q.basis r).Valid := (Reserve.retained r).valid.expand _
@[simp] theorem Operation.length (q : Operation) (r : Request) : (q.basis r).len = r.deq.len := by simp [basis,Reserve.same_len]
theorem Operation.room (q : Operation) (ok : q.accepted r) : (q.basis r).len < (q.basis r).cap := by
  simpa [basis] using Reserve.spare _ ok.2
def Operation.spec (q : Operation) (r : Request) :=
  let o := q.result r
  r.call false q.arity (some o.deq.owner) (if o.ok then some 0 else none) o.mem (q.units r)
abbrev Certificate (p : Checked) (proc : CheckedProc) (q : Operation) := ScalarCall false q.arity q.spec p proc

theorem Operation.added (q : Operation) (r : Request) (yes : (q.result r).ok) :
    let v := (q.result r).deq
    q.valid r ∧ v.Valid ∧ v.len = r.deq.len+1 ∧ v.items = r.deq.items.insertIdx (q.index r) (q.word r) := by
  have ok := (q.ok r).mp yes
  have idx : q.index r ≤ (q.basis r).len := by rw [length]; exact ok.1
  rw [q.published ok]
  exact ⟨ok.1,(q.validated r).insert (q.room ok) idx _,by rw [output,Ring.insert_len idx,length],
    by simp [output,Ring.insert,basis,(Reserve.retained r).items]⟩

theorem Operation.denied (q : Operation) (r : Request) (bad : (q.result r).ok = false) :
    (q.result r).deq = r.deq ∧ (q.result r).mem.held = r.mem.held := by
  by_cases valid_ : q.valid r
  · have no : (Reserve.room r).ok = false := by
      by_cases h : (Reserve.room r).ok <;> simp_all [result]
    rw [result,if_pos valid_]; dsimp only; rw [if_neg (Bool.eq_false_iff.mp no)]
    exact (Reserve.retained r).refusal no
  · rw [result,if_neg valid_]; exact ⟨rfl,rfl⟩

theorem Operation.distance (r : Request) : Operation.insert.units r = min r.a.toNat (r.deq.len-r.a.toNat) := by
  unfold units side remaining index; dsimp only
  split <;> simp_all <;> omega
@[simp] theorem Operation.push_count (r : Request) (s : Side) : (Operation.push s).units r = 0 := by
  cases s <;> simp [units,side,index,remaining,Ring.holeIndex]

end Insert

end Vive.Core.Reference.Library.WordDeque
