-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Read.Model

/-! Subset and disjointness on the resident words of two valid sets.
    An unfinished walk has another live key below the high water mark. -/
namespace Vive.Core.Reference.Library.WordSet.Relation
open Adapter Read
structure Pair where
  left : Table
  right : Table
  src : left.Valid
  dst : right.Valid
  mem : Memory
  policy : RunPolicy
def Pair.swap (x : Pair) : Pair := ⟨x.right,x.left,x.dst,x.src,x.mem,x.policy⟩
def Pair.accepts (x : Pair) (want : Bool) (k : UInt64) := x.right.contains k == want
def Pair.all (x : Pair) (want : Bool) := x.left.items.all (x.accepts want)

theorem subset (x : Pair) : x.all true = true ↔ x.left.items ⊆ x.right.items := by
  simp [Pair.all,List.all_eq_true,Pair.accepts,Table.contains,List.Subset]
  exact ⟨fun h {_} m => h _ m,fun h _ m => h m⟩
theorem disjoint (x : Pair) : x.all false = true ↔ ∀ k∈x.left.items, k∉x.right.items := by
  simp [Pair.all,List.all_eq_true,Pair.accepts,Table.contains]
theorem cannotFit (x : Pair) (lt : x.right.len<x.left.len) : x.all true=false := by
  cases h : x.all true
  · rfl
  · exact False.elim ((Nat.not_le_of_gt lt) (x.src.subsetSize ((subset x).mp h)))
theorem reversed (x : Pair) : x.swap.all false=x.all false := by
  rw [Bool.eq_iff_iff,disjoint,disjoint]
  exact ⟨fun h k l r => h k r l,fun h k r l => h k l r⟩

inductive Query where | subset | superset | disjoint deriving DecidableEq
def answer (x : Pair) : Query → Bool
  | .subset => x.all true
  | .superset => x.swap.all true
  | .disjoint => x.all false
def Pair.units (x : Pair) := max x.left.top x.right.top + min x.left.len x.right.len * max x.left.top x.right.top
theorem Pair.units_swap (x : Pair) : x.swap.units=x.units := by simp [units,swap,Nat.max_comm,Nat.min_comm]
def spec (kind : Query) (x : Pair) : Call :=
  let args := fun w => #[borrow x.left,borrow x.right,w]
  ⟨args none,x.mem,x.policy,x.units,true,args (word (flag (answer x kind))),x.mem⟩

structure Visit extends Pair where
  want : Bool
def Visit.frame (v : Visit) (out : Option Value) : Slots :=
  #[borrow v.left,borrow v.right,word v.left.len.toUInt64,word (flag v.want),out]
def Visit.units (v : Visit) := v.left.top+v.left.len*v.right.top
def Visit.spec (v : Visit) : Call :=
  ⟨v.frame none,v.mem,v.policy,v.units,true,v.frame (word (flag (v.toPair.all v.want))),v.mem⟩
theorem Visit.bound (v : Visit) (h : v.left.len≤v.right.len) : v.units ≤ v.toPair.units := by
  unfold units Pair.units
  rw [Nat.min_eq_left h]
  exact Nat.add_le_add (Nat.le_max_left ..) (Nat.mul_le_mul_left _ (Nat.le_max_right ..))

structure Cursor where
  v : Visit
  at_ : Nat
  saved : Slots
namespace Cursor
variable {x : Cursor}
def rest (x : Cursor) := x.v.left.slots.drop x.at_
def keys (x : Cursor) := values x.rest
def remaining (x : Cursor) := x.keys.length
def head (x : Cursor) := x.v.left.row.cell x.at_
def item (x : Cursor) := x.head.getD 0
def accepts (x : Cursor) := x.v.toPair.accepts x.v.want
def result (x : Cursor) := x.keys.all x.accepts
def budget (x : Cursor) := x.rest.length+x.remaining*x.v.right.top
def next (x : Cursor) (save : Slots) : Cursor := ⟨x.v,x.at_+1,save⟩
theorem fits (x : Cursor) : x.remaining ≤ x.rest.length := List.length_filterMap_le ..
theorem bounded (x : Cursor) : x.remaining < UInt64.size := by
  have c := cap_fit x.v.src.fits
  have b := x.v.src.extent
  have k := x.fits
  change x.v.left.slots.length ≤ x.v.left.cap at b
  simp only [rest,List.length_drop] at k
  exact Nat.lt_of_le_of_lt (by omega) c
theorem inside (h : x.remaining≠0) : x.at_<x.v.left.top := by
  have k := x.fits
  simp only [rest,List.length_drop] at k
  unfold Table.top; omega
theorem split (h : x.remaining≠0) (s) : x.rest = x.head :: (x.next s).rest := by
  have lt : x.at_<x.v.left.slots.length := inside h
  change x.v.left.slots.drop x.at_ = x.v.left.slots[x.at_]?.join :: x.v.left.slots.drop (x.at_+1)
  rw [getElem?_pos x.v.left.slots x.at_ lt]; exact List.drop_eq_getElem_cons lt
theorem hole (h : x.remaining≠0) (e : x.head=none) (s) : x.keys=(x.next s).keys := by
  unfold keys; rw [split h s,e]; rfl
theorem found (h : x.remaining≠0) (e : x.head=some x.item) (s) : x.keys=x.item::(x.next s).keys := by
  unfold keys; rw [split h s,e]; rfl
end Cursor
end Vive.Core.Reference.Library.WordSet.Relation
