-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Read.Model

/-! Subset and disjointness on the resident keys of two valid sets.
    An unfinished walk has another live key below the high water mark. -/
namespace Vive.Core.Reference.Library.WordSet.Relation
open Adapter Read
class Laws (K : Type) [Key K] [QueryKey K] : Prop where
  same : Equivalence (fun x y : K => QueryKey.same x y = true)
  empty : Key.work (default : K)=0

instance : Laws UInt64 where
  same := by
    change Equivalence (fun x y : UInt64 => (x==y)=true)
    simp only [beq_iff_eq]
    exact ⟨Eq.refl,Eq.symm,Eq.trans⟩
  empty := rfl

structure Pair (K : Type := UInt64) [Key K] [QueryKey K] [DecidableEq K] where
  left : Table K
  right : Table K
  leftOK : QueryKey.valid left
  rightOK : QueryKey.valid right
  mem : Memory
  policy : RunPolicy

variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]
theorem Pair.src (x : Pair K) : x.left.Valid := QueryKey.full x.leftOK
theorem Pair.dst (x : Pair K) : x.right.Valid := QueryKey.full x.rightOK
def Pair.swap (x : Pair K) : Pair K := ⟨x.right,x.left,x.rightOK,x.leftOK,x.mem,x.policy⟩
def includes (t : Table K) (k : K) := t.contains (QueryKey.select t k)
def Pair.accepts (x : Pair K) (want : Bool) (k : K) := includes x.right k == want
def Pair.all (x : Pair K) (want : Bool) := x.left.items.all (x.accepts want)

theorem matched {t : Table K} (v : QueryKey.valid t) (k : K) :
    includes t k ↔ ∃ y∈t.items, QueryKey.same y k := by
  simp only [includes,Table.contains,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_,h,(QueryKey.agrees v k _ h).mpr rfl⟩
  · rintro ⟨y,live,ok⟩
    exact (QueryKey.agrees v k y live).mp ok ▸ live

theorem subset (x : Pair K) :
    x.all true=true ↔ ∀ k∈x.left.items, ∃ y∈x.right.items, QueryKey.same y k := by
  simp [Pair.all,List.all_eq_true,Pair.accepts,matched x.rightOK]
theorem disjoint (x : Pair K) :
    x.all false=true ↔ ∀ k∈x.left.items, ∀ y∈x.right.items, ¬QueryKey.same y k := by
  simp [Pair.all,List.all_eq_true,Pair.accepts,←Bool.not_eq_true,matched x.rightOK]

theorem cannotFit [Laws K] (x : Pair K) (lt : x.right.len<x.left.len) : x.all true=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let f := QueryKey.select x.right
  have live (k : K) (h : k∈x.left.items) : f k∈x.right.items :=
    of_decide_eq_true ((matched x.rightOK k).mpr ((subset x).mp yes k h))
  have ok (k : K) (h : k∈x.left.items) : QueryKey.same (f k) k :=
    (QueryKey.agrees x.rightOK k _ (live k h)).mpr rfl
  have inject : (x.left.items.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ x.src.unique
    intro a b ma mb ne eq
    have left := ok a ma
    rw [eq] at left
    have link := Laws.same.trans (Laws.same.symm left) (ok b mb)
    have u := (QueryKey.agrees x.leftOK b a ma).mp link
    have v := (QueryKey.agrees x.leftOK b b mb).mp (Laws.same.refl b)
    exact ne (u.trans v.symm)
  have sub : (x.left.items.map f) ⊆ x.right.items := by
    intro k h
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h
    exact live i mem
  exact Nat.not_le_of_gt lt (by simpa [Table.len] using length_le _ _ inject sub)

theorem reversed [Laws K] (x : Pair K) : x.swap.all false=x.all false := by
  rw [Bool.eq_iff_iff,disjoint,disjoint]
  exact ⟨fun h k l y r same => h y r k l (Laws.same.symm same),
    fun h k l y r same => h y r k l (Laws.same.symm same)⟩

inductive Query where | subset | superset | disjoint deriving DecidableEq
def answer (x : Pair K) : Query → Bool
  | .subset => x.all true
  | .superset => x.swap.all true
  | .disjoint => x.all false
def probes (keys : List K) (t : Table K) := (keys.map (Request.queryWork t)).sum
def fee (l r : Table K) := if l.len≤r.len then probes l.items r else 0
def Pair.units (x : Pair K) :=
  max x.left.top x.right.top + max (fee x.left x.right) (fee x.right x.left)
theorem Pair.units_swap (x : Pair K) : x.swap.units=x.units := by simp [units,swap,Nat.max_comm]
private theorem wordFee (t u : Table) (v : u.Valid) :
    fee t u ≤ min t.len u.len * max t.top u.top := by
  have total (xs : List UInt64) : probes xs u ≤ xs.length * u.top := by
    induction xs with
    | nil => simp [probes]
    | cons x xs rest =>
      have single := Request.bound v x rfl
      simp only [probes,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
      omega
  unfold fee
  split
  · rename_i lt
    rw [Nat.min_eq_left lt]
    exact Nat.le_trans (total _) (Nat.mul_le_mul_left _ (Nat.le_max_right ..))
  · exact Nat.zero_le _

theorem Pair.word_bound (x : Pair) :
    x.units ≤ max x.left.top x.right.top + min x.left.len x.right.len * max x.left.top x.right.top := by
  unfold units
  apply Nat.add_le_add_left
  apply Nat.max_le.mpr
  exact ⟨wordFee _ _ x.dst,by simpa only [Nat.min_comm,Nat.max_comm] using wordFee x.right x.left x.src⟩

def spec (kind : Query) (x : Pair K) : Call :=
  let args := fun w => #[borrow x.left,borrow x.right,w]
  ⟨args none,x.mem,x.policy,x.units,true,args (word (flag (answer x kind))),x.mem⟩

structure Visit (K : Type := UInt64) [Key K] [QueryKey K] [DecidableEq K] extends Pair K where
  want : Bool
def Visit.frame (v : Visit K) (out : Option Value) : Slots :=
  #[borrow v.left,borrow v.right,word v.left.len.toUInt64,word (flag v.want),out]
def Visit.units (v : Visit K) := v.left.top+probes v.left.items v.right
def Visit.spec (v : Visit K) : Call :=
  ⟨v.frame none,v.mem,v.policy,v.units,true,v.frame (word (flag (v.toPair.all v.want))),v.mem⟩
theorem Visit.bound (v : Visit K) (h : v.left.len≤v.right.len) : v.units ≤ v.toPair.units := by
  unfold units Pair.units
  rw [show fee v.left v.right=probes v.left.items v.right by simp [fee,h]]
  exact Nat.add_le_add (Nat.le_max_left ..) (Nat.le_max_left ..)

structure Cursor (K : Type := UInt64) [Key K] [QueryKey K] [DecidableEq K] where
  v : Visit K
  at_ : Nat
  saved : Slots
namespace Cursor
variable {x : Cursor K}
def rest (x : Cursor K) := x.v.left.slots.drop x.at_
def keys (x : Cursor K) := values x.rest
def remaining (x : Cursor K) := x.keys.length
def head (x : Cursor K) := x.v.left.row.cell x.at_
def item (x : Cursor K) := x.head.getD default
def accepts (x : Cursor K) := x.v.toPair.accepts x.v.want
def result (x : Cursor K) := x.keys.all x.accepts
def budget (x : Cursor K) := x.rest.length+probes x.keys x.v.right
def next (x : Cursor K) (save : Slots) : Cursor K := ⟨x.v,x.at_+1,save⟩
theorem fits (x : Cursor K) : x.remaining ≤ x.rest.length := List.length_filterMap_le ..
theorem bounded (x : Cursor K) : x.remaining < UInt64.size := by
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
