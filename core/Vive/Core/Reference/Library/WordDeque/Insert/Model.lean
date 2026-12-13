-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Hole.Travel
import Vive.Core.Reference.Library.WordDeque.Reserve.Grow
import Vive.Core.Reference.Library.Adapter.Structure

/-! A push opens an endpoint vacancy. Indexed insertion starts at
    the nearer end, moves the vacancy to the requested position,
    and publishes the item in logical sequence order. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Insert
open Adapter

variable {r : Offer α}

inductive Operation where | push (side : Side) | insert
  deriving DecidableEq
def Operation.all : List Operation := [.push .front,.push .back,.insert]
theorem Operation.covers (q : Operation) : q ∈ Operation.all := by rcases q with (_ | _) | _ <;> decide
def Operation.name : Operation → String | .push s => "push_" ++ s.name | .insert => "insert"
def Operation.arity : Operation → Arity | .push _ => .one | .insert => .two
def Operation.index (r : Offer α) : Operation → Nat | .push s => r.deq.holeIndex s | .insert => r.a.toNat
def Operation.remaining (q : Operation) (r : Offer α) := r.deq.len-q.index r
def Operation.side (r : Offer α) : Operation → Side
  | .push s => s | .insert => if r.deq.len-r.a.toNat < r.a.toNat then .back else .front
def Operation.valid (q : Operation) (r : Offer α) := q.index r ≤ r.deq.len
instance (q : Operation) (r : Offer α) : Decidable (q.valid r) := inferInstanceAs (Decidable (_ ≤ _))
def Operation.units (q : Operation) (r : Offer α) := if q.side r = .front then q.index r else q.remaining r

abbrev current (r : Offer α) := (Reserve.room r.toRequest).deq
def Operation.basis (q : Operation) (r : Offer α) := (current r).expand (q.side r)
def Operation.offset (q : Operation) (r : Offer α) := (q.basis r).pos (q.index r)
def Operation.output (q : Operation) (r : Offer α) := (q.basis r).insert (q.index r) r.item
def Operation.result (q : Operation) (r : Offer α) : Reserve.Outcome α :=
  if q.valid r then
    let o := Reserve.room r.toRequest
    if o.ok then {o with deq := q.output r} else o
  else Reserve.stay r.toRequest false
def Operation.accepted (q : Operation) (r : Offer α) := q.valid r ∧ (Reserve.room r.toRequest).ok
theorem Operation.ok (q : Operation) (r : Offer α) : (q.result r).ok ↔ q.accepted r := by
  by_cases valid : q.valid r <;> by_cases room : (Reserve.room r.toRequest).ok <;> simp [result,accepted,valid,room,Reserve.stay]
theorem Operation.published (q : Operation) (h : q.accepted r) : (q.result r).deq = q.output r := by
  simp [result,h.1,h.2]

theorem Operation.validated (q : Operation) (r : Offer α) : (q.basis r).Valid := (Reserve.retained r.toRequest).valid.expand _
@[simp] theorem Operation.length (q : Operation) (r : Offer α) : (q.basis r).len = r.deq.len := by simp [basis,Reserve.same_len]
theorem Operation.room (q : Operation) (ok : q.accepted r) : (q.basis r).len < (q.basis r).cap := by
  simpa [basis] using Reserve.spare _ ok.2
def Operation.frame (q : Operation) (v index item a b : β) : Array β :=
  q.arity.frame v (if q = .insert then index else item) item a b
def Operation.spec (q : Operation) (r : Offer α) : Adapter.Call :=
  let o := q.result r
  let frame := fun (v : Ring α) => q.frame (some v.owner) (word r.a) (some (Resident.value r.item))
  ⟨frame r.deq none none,r.mem,r.policy,q.units r,true,
    frame o.deq (word (if o.ok then 0 else 1)) (word 0),o.mem⟩
abbrev Certificate (p : Checked) (proc : CheckedProc) (q : Operation) :=
  ScalarCall false q.arity (q.spec (α:=UInt64)) p proc

theorem Operation.added (q : Operation) (r : Offer α) (yes : (q.result r).ok) :
    let v := (q.result r).deq
    q.valid r ∧ v.Valid ∧ v.len = r.deq.len+1 ∧ v.items = r.deq.items.insertIdx (q.index r) r.item := by
  have ok := (q.ok r).mp yes
  have idx : q.index r ≤ (q.basis r).len := by rw [length]; exact ok.1
  rw [q.published ok]
  exact ⟨ok.1,(q.validated r).insert (q.room ok) idx _,by rw [output,Ring.insert_len idx,length],
    by simp [output,Ring.insert,basis,(Reserve.retained r.toRequest).items]⟩

theorem Operation.denied (q : Operation) (r : Offer α) (bad : (q.result r).ok = false) :
    (q.result r).deq = r.deq ∧ (q.result r).mem.held = r.mem.held := by
  by_cases valid_ : q.valid r
  · have no : (Reserve.room r.toRequest).ok = false := by
      by_cases h : (Reserve.room r.toRequest).ok <;> simp_all [result]
    rw [result,if_pos valid_]; dsimp only; rw [if_neg (Bool.eq_false_iff.mp no)]
    exact (Reserve.retained r.toRequest).refusal no
  · rw [result,if_neg valid_]; exact ⟨rfl,rfl⟩

theorem Operation.distance (r : Offer α) : Operation.insert.units r = min r.a.toNat (r.deq.len-r.a.toNat) := by
  unfold units side remaining index; dsimp only
  split <;> simp_all <;> omega
@[simp] theorem Operation.push_count (r : Offer α) (s : Side) : (Operation.push s).units r = 0 := by
  cases s <;> simp [units,side,index,remaining,Ring.holeIndex]

end Insert

end Vive.Core.Reference.Library.WordDeque
