-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Allocation.Issue

/-! The allocation policy examines outstanding capacity and the
    attempt index. Successful fresh owners receive consecutive
    identities. Settlement restores the capacity and appends a
    receipt for each word owner in disposal order. -/
namespace Vive.Core.Reference.Library.Collection

namespace Bundle
structure Order where
  kind : Kind
  size : Nat
  deriving DecidableEq
namespace Order
def serial (d : Order) := if d.kind=.owner then 1 else 0
def attempts (d : Order) := if d.size=0 then 0 else 1
def ids (d : Order) (n : Nat) := if d.kind=.owner then [n] else []
def value (d : Order) (id : Nat) := d.kind.fresh d.size id
def admit (p : RunPolicy) (m : Memory) (d : Order) :=
  d.size==0 || (m.held+d.size ≤ p.maxElements && p.denyAttempt != some m.attempts)
def pay (d : Order) (m : Memory) (ok : Bool) :=
  {m with attempts:=m.attempts+d.attempts,
          owners:=m.owners+(if ok then d.serial else 0), held:=m.held+(if ok then d.size else 0)}
def refund (d : Order) (m : Memory) (id : Nat) := {m with held:=m.held-d.size,released:=m.released++(d.ids id).toArray}
private theorem skip (n : Nat) (m : Memory) :
    (List.replicate n (none : Option Value)).foldr
      (fun cell z => match _selected : cell with | none => z | some v => Reference.release v z) m = m := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih
theorem release (d : Order) (id : Nat) (m : Memory) : Reference.release (d.value id) m=d.refund m id := by
  rcases d with ⟨k,n⟩
  cases k
  · simp [value,Kind.fresh,Reference.release,refund,ids]
  · unfold value Kind.fresh
    rw [Reference.release,←Array.foldr_toList,Array.toList_replicate,Array.size_replicate]
    calc
      _ = {m with held:=m.held-n} := skip n _
      _ = _ := by simp [refund,ids]
  · simp [value,Kind.fresh,Reference.release,refund,ids]

theorem decision (k : Kind) (x : Scalar) (r : Input) (m : Memory) :
    ((Demand.fresh k x).ask r m).1=(Order.mk k (index r x)).admit r.policy m := by
  simp only [Demand.ask,Demand.alloc,Reference.request,admit]
  split <;> simp_all
theorem charge (d : Order) (x : Scalar) (r : Input) (m : Memory)
    (size : d.size=index r x) (ok : d.admit r.policy m=b) :
    (Demand.fresh d.kind x).paid r m b=d.pay m b := by
  rcases d with ⟨k,n⟩
  dsimp only at size; subst n
  unfold admit at ok
  by_cases z : index r x=0
  · simp [z] at ok
    subst b
    cases k <;> simp [Demand.paid,Demand.ask,Demand.alloc,Reference.request,pay,attempts,z,serial,Demand.creates,Demand.relinquish]
  · simp only [beq_eq_false_iff_ne.mpr z,Bool.false_or] at ok
    simp only [Demand.paid,Demand.ask,Demand.alloc,Reference.request,beq_eq_false_iff_ne.mpr z,Bool.false_eq_true,↓reduceIte,ok]
    cases b <;> cases k <;> simp [pay,attempts,z,serial,Demand.creates,Demand.relinquish]
end Order

def size (orders : List Order) := (orders.map Order.size).sum
def attempts (orders : List Order) := (orders.map Order.attempts).sum
def serial (orders : List Order) := (orders.map Order.serial).sum
def values (id : Nat) : List Order → List Value
  | [] => []
  | d::ds => d.value id :: values (id+d.serial) ds
def ids (id : Nat) : List Order → List Nat
  | [] => []
  | d::ds => d.ids id ++ ids (id+d.serial) ds
theorem consecutive (ds : List Order) (id : Nat) : ids id ds=List.range' id (serial ds) := by
  induction ds generalizing id with
  | nil => rfl
  | cons d ds ih =>
    by_cases own : d.kind=Kind.owner
    · simp [ids,Order.ids,Order.serial,own,ih,serial,Nat.add_comm 1,List.range'_succ]
    · simp [ids,Order.ids,Order.serial,own,ih,serial]
end Bundle

end Vive.Core.Reference.Library.Collection
