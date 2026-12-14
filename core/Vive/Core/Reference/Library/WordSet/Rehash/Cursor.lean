-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Rehash.Model

/-! The two rehash loops share one accumulator invariant. A
    compacting scan has emptied the processed prefix in its
    source backing; dense growth borrows each item in place. -/
namespace Vive.Core.Reference.Library.WordSet.Rehash
variable {K : Type} [Key K]

open WordDeque (Image)
def pad (i : Nat) (xs : Cells K) := List.replicate i none ++ xs
omit [Key K] in
@[simp] theorem pad_ (i : Nat) (xs : Cells K) : pad i (none::xs)=pad (i+1) xs := by
  have h : List.replicate (i+1) (none : Option K) = List.replicate i none ++ [none] :=
    List.replicate_append_replicate.symm
  simp [pad,h,List.append_assoc]

structure Cursor (dense : Bool) (K : Type := UInt64) [Key K] where
  src : Input K
  acc : Table K
  same : acc.cap=src.cap
  todo : Cells K
  valid : Building acc todo
  i : Nat
  extent : i+todo.length=src.t.top
  full : dense → src.dense ∧ acc.top=i ∧ Supply.dense todo
  saved : Slots

def begin_ (x : Input K) (b : Bool) (h : b → x.dense) (s : Slots) : Cursor b K where
  src := x
  acc := x.first b
  same := x.width b
  todo := x.t.slots
  valid := x.starts b
  i := 0
  extent := Nat.zero_add _
  full b := ⟨h b,by rw [x.blank]; rfl,Supply.full x.valid (h b)⟩
  saved := s

namespace Cursor
variable {d : Bool}
def orig (x : Cursor d K) := if d then image (x.acc.slots++x.todo) x.src.cap else image (pad x.i x.todo) x.src.t.cap
def done (x : Cursor d K) := build x.acc x.todo
def key (x : Cursor d K) := x.todo.head?.join.getD default
def head (x : Cursor d K) := home x.acc.cap x.key
def addr (x : Cursor d K) := Addr.link x.acc.top
def value (x : Cursor d K) := x.acc.links x.head
def shift (x : Cursor d K) (h : x.todo=w::xs) (s : Slots) : Cursor d K where
  src := x.src
  acc := add x.acc w
  same := (cap_add ..).trans x.same
  todo := xs
  valid := (h ▸ x.valid).next
  i := x.i+1
  extent := by have k := x.extent; rw [h,List.length_cons] at k; omega
  full b := by
    obtain ⟨a,u,good⟩ := x.full b
    rw [h] at good
    refine ⟨a,?_,fun k => good (.tail _ k)⟩
    have z : Building x.acc (w::xs) := h ▸ x.valid
    cases w
    · exact False.elim (good (.head _))
    · rw [z.extent,u]
  saved := s
@[simp] theorem done_step (x : Cursor d K) (k : x.todo=w::xs) (s) : (x.shift k s).done=x.done := by
  simp only [done,shift,k,build]
theorem within (x : Cursor d K) : x.i≤x.src.t.top := by have := x.extent; omega
theorem bound (x : Cursor d K) : x.i<2^64 := Nat.lt_of_le_of_lt (Nat.le_trans x.within x.src.valid.extent) (cap_fit x.src.valid.fits)
theorem sized (x : Cursor d K) : x.src.t.top<2^64 := Nat.lt_of_le_of_lt x.src.valid.extent (cap_fit x.src.valid.fits)
theorem previous (x : Cursor d K) : x.acc.links vacant=0 := Supply.free_nil x.valid.valid x.valid.dense
theorem free (x : Cursor true K) : x.src.t.links vacant=0 := Supply.free_nil x.src.valid (x.full rfl).1
theorem index (x : Cursor d K) : Supply.index x.acc = x.acc.top := Supply.fresh _ x.valid.dense

inductive Pick where | end_ | hole | word deriving DecidableEq
def pick (x : Cursor d K) := match x.todo with | [] => Pick.end_ | none::_ => .hole | some _::_ => .word
theorem end_ (x : Cursor d K) : x.pick=.end_ ↔ x.todo=[] := by
  unfold pick; split <;> simp_all
theorem hole (x : Cursor d K) (h : x.pick=.hole) : x.todo=none::x.todo.tail := by
  unfold pick at h; split at h <;> simp_all
theorem word_ (x : Cursor d K) (h : x.pick=.word) : x.todo=some x.key::x.todo.tail := by
  unfold pick at h; split at h <;> simp_all [key]
theorem no_hole (x : Cursor true K) : x.pick≠.hole := by
  intro h; exact (x.full rfl).2.2 (by rw [x.hole h]; exact .head _)
theorem spare (x : Cursor d K) (h : x.pick=.word) : x.acc.top < x.acc.cap := ((x.word_ h) ▸ x.valid).spare
theorem inRange (x : Cursor d K) (h : x.pick≠.end_) : x.i < x.orig.cap := by
  have room := List.length_pos_iff.mpr (mt x.end_.mpr h)
  have b := x.extent
  have old := x.src.valid.extent
  have dst := x.src.enough
  unfold orig; split
  · have full := (x.full (by assumption)).1
    have e : x.src.t.len=x.src.t.top := Supply.size (Supply.full x.src.valid full)
    simp only [image]; omega
  · simp only [image]; omega
theorem resident (x : Cursor d K) (ok : x.pick=.word) : x.orig.cell x.i=some x.key := by
  have fetch (s : Cells K) (y : Nat) (len : s.length=y) : (s++x.todo)[y]?.join=some x.key := by
    rw [List.getElem?_append_right (by omega),len,Nat.sub_self,x.word_ ok]; rfl
  unfold orig; split
  · exact fetch _ _ (x.full (by assumption)).2.1
  · exact fetch _ _ List.length_replicate
theorem absent (x : Cursor false K) (h : x.pick=.hole) : x.orig.cell x.i=none := by
  change (pad x.i x.todo)[x.i]?.join=none
  rw [pad,List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self,x.hole h]; rfl
end Cursor

end Vive.Core.Reference.Library.WordSet.Rehash
