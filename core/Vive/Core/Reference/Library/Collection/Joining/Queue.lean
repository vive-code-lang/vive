-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Model

/-! An independent schedule alternates original rows with
    separator segments. A cursor retains its absolute row number
    even when several consecutive segments are empty. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining

structure Place where
  row : Nat
  gap : Bool := false
  deriving DecidableEq
namespace Place
def first : Place := ⟨0,false⟩
def next (p : Place) (joined : Bool) : Place := if p.gap then ⟨p.row,false⟩ else ⟨p.row+1,joined⟩
end Place
abbrev Blocks := List (List Value)
def sequence (sep : List Value) (m : Bool) : List Row → Blocks
  | [] => []
  | x::xs => x.items.toList :: (if m && !xs.isEmpty then [sep] else []) ++ sequence sep m xs
theorem flattened (r : Request) (m : Bool) (xs : List Row) :
    (sequence (cells r.sep) m xs).flatten=contents (r.gap m) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sequence,contents]
    cases m <;> cases xs <;> simp [Request.gap,ih,List.append_assoc]
inductive Segment (r : Request) (m : Bool) : Place → List Value → Prop
  | row (seen : r.rows.data[i]?=some (Dense.box x)) (small : size x<2^64) : Segment r m ⟨i,false⟩ x.items.toList
  | gap (paired : m=true) (nz : i≠0) (index : i<r.rows.len) : Segment r m ⟨i,true⟩ (cells r.sep)
theorem Segment.length (h : Segment r m p vs) : vs.length<2^64 := by
  cases h with
  | row _ s => simpa using s
  | gap _ _ _ => rw [extent];exact r.bound
theorem Segment.index (h : Segment r m p vs) : p.row<r.rows.len := by
  cases h with
  | row e _ =>
    have := congrArg Option.isSome e
    simp at this
    simpa [Rows.len,r.rows.count] using this
  | gap _ _ i => exact i
inductive Chain (r : Request) (m : Bool) : Place → Blocks → Prop
  | nil : Chain r m p []
  | cons : Segment r m p vs → Chain r m (p.next m) rest → Chain r m p (vs::rest)
private theorem queue (r : Request) (m : Bool) (xs : List Row) (h : r.rows.entries.drop i=xs) :
    Chain r m ⟨i,false⟩ (sequence (cells r.sep) m xs) := by
  induction xs generalizing i with
  | nil => exact .nil
  | cons x xs ih =>
    rw [sequence]
    apply Chain.cons (.row (r.rows.head h) (r.rows.resident h))
    have t := r.rows.tail h
    have more := ih t
    cases m
    · exact more
    · cases xs
      · exact .nil
      · exact .cons (.gap rfl (Nat.succ_ne_zero _) (r.rows.below t)) more

structure Cursor where
  place : Place
  pos : Nat
  blocks : Blocks
namespace Cursor
variable (c : Cursor)
def start (r : Request) (m : Bool) : Cursor := ⟨.first,0,sequence (cells r.sep) m r.rows.entries⟩
def here := c.blocks.head?.getD []
def unread := c.here.drop c.pos ++ c.blocks.tail.flatten
def head := c.here[c.pos]?
def ready := c.pos<c.here.length
def valid (r : Request) (m : Bool) := Chain r m c.place c.blocks ∧ c.pos≤c.here.length
def further (m : Bool) : Cursor := ⟨c.place.next m,0,c.blocks.tail⟩
def bump := {c with pos:=c.pos+1}
def find (m : Bool) (p : Place) (i : Nat) : Blocks → Cursor
  | [] => ⟨p,i,[]⟩
  | b::bs => if i<b.length then ⟨p,i,b::bs⟩ else find m (p.next m) 0 bs
def seek (m : Bool) := find m c.place c.pos c.blocks
theorem start_valid : (start r m).valid r m := ⟨queue r m _ rfl,Nat.zero_le _⟩
@[simp] theorem start_unread : (start r m).unread=r.xs m := by
  have eq (bs : Blocks) : (bs.head?.getD []) ++ bs.tail.flatten=bs.flatten := by cases bs <;> rfl
  exact (eq _).trans (flattened ..)
theorem onBlock (v : c.valid r m) (h : c.blocks≠[]) : Segment r m c.place c.here := by
  cases c with | mk p i bs =>
    cases bs
    · contradiction
    · cases v.1 with |cons a b=>exact a
theorem some_ (e : c.unread≠[]) : c.blocks≠[] := by
  intro h;apply e;simp [unread,here,h]
theorem advanced (ok : c.ready) (v : c.valid r m) : c.bump.valid r m := ⟨v.1,ok⟩
theorem split (ok : c.ready) :
    c.unread=c.here[c.pos] :: c.bump.unread := by
  unfold unread
  rw [List.drop_eq_getElem_cons ok];rfl
theorem hold (ok : c.ready) : c.seek m=c := by
  cases c with | mk p i bs =>
    cases bs
    · contradiction
    · rename_i x xs;change i<x.length at ok
      rw [seek,find,if_pos ok]
theorem later (h : c.blocks≠[]) (end_ : c.pos=c.here.length) :
    c.seek m=(c.further m).seek m ∧ c.unread=(c.further m).unread := by
  obtain ⟨p,i,bs⟩ := c
  cases bs
  · contradiction
  · rename_i x xs
    change i=x.length at end_
    subst i
    constructor
    · simp [seek,find,further]
    · cases xs <;> simp [unread,here,further]
theorem continued (h : c.blocks≠[]) (v : c.valid r m) : (c.further m).valid r m := by
  obtain ⟨p,i,bs⟩ := c
  cases bs
  · contradiction
  · cases v.1 with |cons _ b=>exact ⟨b,Nat.zero_le _⟩
end Cursor
namespace Cursor
inductive Route (r : Request) (m : Bool) : Cursor → Prop
  | hit (v : c.valid r m) (nonempty : c.blocks≠[]) (live : c.ready) : Route r m c
  | skip (v : c.valid r m) (nonempty : c.blocks≠[]) (ended : c.pos=c.here.length)
      (next : Route r m (c.further m)) : Route r m c
theorem route (c : Cursor) (v : c.valid r m) (live : c.unread≠[]) : Route r m c := by
  have nonempty := c.some_ live
  by_cases h : c.pos<c.here.length
  · exact .hit v nonempty h
  · have eq : c.pos=c.here.length := Nat.le_antisymm v.2 (Nat.le_of_not_gt h)
    exact .skip v nonempty eq (route _ (c.continued nonempty v) ((c.later (m:=m) nonempty eq).2 ▸ live))
termination_by c.blocks.length
decreasing_by
  have : c.blocks.length>0 := List.length_pos_iff.mpr nonempty
  simp [further];omega
theorem found (c : Cursor) (h : Route r m c) :
    (c.seek m).valid r m ∧ (c.seek m).ready ∧ (c.seek m).unread=c.unread := by
  induction h with
  | hit v _ h => rw [hold _ h];exact ⟨v,h,rfl⟩
  | skip _ n e _ ih =>
    obtain ⟨a,b⟩ := later (m:=m) _ n e
    rw [a,b];exact ih
end Cursor
end Joining

end Vive.Core.Reference.Library.Collection
