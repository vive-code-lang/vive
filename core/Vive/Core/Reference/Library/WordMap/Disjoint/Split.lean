-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Disjoint.Plan.Model
import Vive.Core.Reference.Library.MapDisjoint.Restored
import Vive.Core.Reference.Library.MapDisjoint.Domain
import Vive.Core.Reference.Library.Sparse.Encoding
import Vive.Core.Reference.Library.WordMap.Storage

/-! Split the table by query position. Each ticket and payload comes
    from the original resident, even for equal-content query keys. -/
namespace Vive.Core.Reference.Library.WordMap.Disjoint.Input
open MapDisjoint (Batch Ticket)
open Sparse.Occupancy
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K] (r : Input K)

def ticket (i : Nat) : Ticket :=
  let x := r.query i
  ⟨x.slot,KeyForm.hash x.key,KeyForm.stored x.key⟩
def pos (i : Nat) := (r.ticket i).pos.toNat
def payload (i : Nat) := (r.query i).resident
def entry (i : Nat) := ((r.ticket i).pair (r.payload i)).bucket

def blank : Batch := ⟨Array.replicate r.n none,Array.replicate r.n none,r.t.buckets r.read,mask r.t.width⟩
def move (b : Batch) (i : Nat) : Batch :=
  {b with keys:=b.keys.set! i (some (r.ticket i)),values:=b.values.set! i (some (r.payload i)),
          cells:=b.cells.set! (r.pos i) none}
def split (r : Input K) : Nat → Batch
  | 0 => r.blank
  | i+1 => if r.hit i then r.move (r.split i) i else r.split i

theorem initial : r.blank.mapOwner=r.map := by
  have h := Sparse.quantity r.t.cells.toList (fun x => x.record r.read) 0
  have eq : total (r.t.buckets r.read)=r.t.len := by
    simpa only [Table.buckets,Table.len,Table.entries,Sparse.count,Sparse.items,Sparse.encode,total,
      Array.toList_map,List.replicate_zero,List.append_nil] using h
  simp only [Batch.mapOwner,Batch.buckets,blank,eq];rfl

theorem original (hit : r.hit i) : r.blank.cells[r.pos i]?=some (some (r.entry i)) :=
  Table.occupied (r.chosen i hit)
theorem layout (i) :
    (r.split i).keys.size=r.n ∧ (r.split i).values.size=r.n ∧
    (r.split i).cells.size=r.t.width ∧ (r.split i).mask=mask r.t.width := by
  induction i with
  | zero => simp [split,blank]
  | succ i ih => rw [split]; split <;> simpa [move,Array.set!_eq_setIfInBounds] using ih

theorem positions (i j) (le : i≤r.n) :
    (r.split i).ticket j=(if j<i ∧ r.hit j then some (r.ticket j) else none) ∧
    (r.split i).replacement j=(if j<i ∧ r.hit j then some (r.payload j) else none) := by
  induction i with
  | zero => simp [split,blank,Batch.ticket,Batch.replacement]
  | succ i ih =>
    have known := ih (by omega)
    rw [split]
    by_cases e : i=j
    · subst j
      by_cases hit : r.hit i
      · have k : i<(r.split i).keys.size := by rw [(r.layout i).1];omega
        have v : i<(r.split i).values.size := by rw [(r.layout i).2.1];omega
        simp [hit,move,Batch.ticket,Batch.replacement,Array.set!_eq_setIfInBounds,k,v]
      · simpa [hit] using known
    · have eq : (j<i+1)=(j<i) := propext (by omega)
      by_cases hit : r.hit i <;>
        simpa [eq,hit,move,Batch.ticket,Batch.replacement,Array.set!_eq_setIfInBounds,e] using known

theorem same (i j) (other : ∀ k<i, r.hit k → r.pos k≠j) :
    (r.split i).cells[j]?=r.blank.cells[j]? := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := ih (fun k lt => other k (by omega))
    by_cases hit : r.hit i
    · simpa [split,hit,move,Array.set!_eq_setIfInBounds,other i (by omega) hit] using h
    · simpa [split,hit] using h

theorem disjoint (ok : r.stop 0 r.n=r.n) (u : i<r.n) (v : j<i) (a : r.hit i) (b : r.hit j) :
    r.pos j≠r.pos i := fun h => r.distinct_positions.mp ok i u j v a b (UInt64.toNat_inj.mp h)
theorem live (ok : r.stop 0 r.n=r.n) (lt : i<r.n) (hit : r.hit i) :
    (r.split i).cells[r.pos i]?=some (some (r.entry i)) :=
  (r.same i _ (fun _ le h => r.disjoint ok lt le hit h)).trans (r.original hit)
theorem vacancy (ok : r.stop 0 r.n=r.n) (i) (le : i≤r.n) (j) (lt : j<i) (hit : r.hit j) :
    (r.split i).cells[r.pos j]?=some none := by
  induction i with
  | zero => contradiction
  | succ i ih =>
    by_cases e : i=j
    · subst j
      have bound := (Array.getElem?_eq_some_iff.mp (r.live ok (by omega) hit)).1
      simp [split,hit,move,Array.set!_eq_setIfInBounds,bound]
    · have h := ih (by omega) (by omega)
      by_cases a : r.hit i
      · have ne := r.disjoint ok (by omega) (by omega) a hit
        simpa [split,a,move,Array.set!_eq_setIfInBounds,Ne.symm ne] using h
      · simpa [split,a] using h
end Vive.Core.Reference.Library.WordMap.Disjoint.Input
