-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Collect.Cut

namespace ViveProofs.Libraries.BTree.Divide

open Vive.Core Reference Library IndexedSort
variable {v : Arena}

def capacity (x : Entry.Needle v) := if (moving x).n=0 then 0 else (moving x).capacity

def lower (up : Bool) (a b : Arena) := if up then a else b
def upper (up : Bool) (a b : Arena) := if up then b else a

/-- A zero-length side uses a fresh zero-capacity arena. Otherwise
    only the smaller side crosses into the new allocation. -/
inductive Partition (x : Entry.Needle v) (m : Memory) : Arena → Arena → Prop where
  | empty (zero : (moving x).n=0) (image : b.object=Vacancy.Allocation.image m 0) (order : b.projection=v.projection)
      (len : b.n=0) (ready : Insert.Available b) : Partition x m v b
  | split (live : (moving x).n≠0) (image : buf.object=Vacancy.Allocation.image m (moving x).capacity)
      (parts : Pieces x buf a b) : Partition x m a b

/-- Allocation is the only possible refusal under the insertion
    precondition. Neither split algorithm allocates later. -/
inductive Outcome (x : Entry.Needle v) (pol : RunPolicy) (m : Memory) : Bool → Arena → Option Arena → Memory → Prop where
  | refused (no : Vacancy.Allocation.Receipt pol m (capacity x) false out) : Outcome x pol m false v none out
  | granted (yes : Vacancy.Allocation.Receipt pol m (capacity x) true out) (parts : Partition x m a b) :
      Outcome x pol m true (lower (high x) a b) (some (upper (high x) a b)) out

variable {x : Entry.Needle v}

theorem Partition.exact_ (g : Partition x m a b) (v_ : Insert.Available v) :
    (staying x).Kept a ∧ (moving x).Bindings b.toStore ∧ Insert.Available b := by
  cases g with
  | empty zero _ order len ready =>
    have same := Collect.remainder x
    rw [zero] at same
    exact ⟨same ▸ Collect.whole v_ _,⟨order,len.trans zero.symm,by omega,by omega⟩,ready⟩
  | split _ _ parts => exact ⟨parts.kept,by rw [parts.dense];exact (moving x).exact_,parts.ready⟩

theorem Outcome.denied (g : Outcome x pol m false a b out) :
    a=v ∧ b=none ∧ out.held=m.held ∧ (moving x).n≠0 := by
  cases g with
  | refused no =>
    refine ⟨rfl,rfl,no.refusal,fun impossible => ?_⟩
    rw [capacity,if_pos impossible] at no
    cases no.zero.1

theorem Outcome.bindings (g : Outcome x pol m true a (some b) out) (v_ : Insert.Available v) :
    (side x false).Bindings a.toStore ∧ (side x true).Bindings b.toStore ∧ Insert.Available a ∧ Insert.Available b := by
  cases g with
  | granted _ pieces =>
    obtain ⟨kept,moved_,ready⟩ := pieces.exact_ v_
    have old := kept.toBindings
    unfold staying at old
    unfold moving at moved_
    cases e : high x <;> rw [e] at old moved_
    · exact ⟨moved_,old,ready,kept.ready⟩
    exact ⟨old,moved_,kept.ready,ready⟩

theorem Outcome.border (g : Outcome x pol m true a (some b) out) (v_ : Insert.Available v) :
    (∀ i, i<a.n → ¬v.order.le x.needle (a.key i)) ∧ (∀ i, i<b.n → v.order.le x.needle (b.key i)) := by
  obtain ⟨left,right,_⟩ := g.bindings v_
  have first : (side x false).start=0 := rfl
  have second : (side x true).start=x.place := rfl
  constructor
  · intro i lo
    rw [left.length] at lo
    rw [left.key i lo,first,Nat.zero_add]
    have hi : i<x.place := lo
    exact (x.cut.2 _ (Nat.lt_of_lt_of_le hi x.cut.1)).mp hi
  intro i lo
  rw [right.length] at lo
  rw [right.key i lo,second]
  have low : i<v.n-x.place := lo
  by_cases on : v.order.le x.needle (v.key (x.place+i))
  · exact on
  have h := (x.cut.2 (x.place+i) (by omega)).mpr on
  omega

end ViveProofs.Libraries.BTree.Divide
