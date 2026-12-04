-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.SpanCopy.Board
import ViveProofs.Renderer.Views.SpanCopy.Backing

/-! Current addresses may appear directly in C loads and
    stores or be held in locals. The most recent definition
    of each scratch object determines its operand value. -/
namespace ViveProofs.Renderer.Views.SpanCopy
open Vive C.Views C.Views.SpanCopy
open Workers (WordVal)
open C.Views.Lanes (word)
open Paint (slot)
variable {w : Worker} {p : Plan} {a : Template w p} {s : Slots} {j : Job} {i : UInt64}

variable {b : UInt8} (h : At a s j i) (ok : Fits a ed)
include h ok

private theorem tagged (used : readTag w ed e = some part_) :
    WordVal (lookup w.vars (board s j i b ed)) e (val j i b part_) := by
  unfold readTag at used
  split at used
  · obtain ⟨idx,pos,seen⟩ := Option.bind_eq_some.mp used
    exact cell pos (wordValue h ok seen)
  · contradiction

private theorem widened (used : readTag w ed e false = some part_) :
    WordVal (lookup w.vars (board s j i b ed)) (.cast .u64 e) (val j i b part_) := by
  unfold readTag at used
  split at used
  · obtain ⟨idx,pos,seen⟩ := Option.bind_eq_some.mp used
    exact eval_cast_eq (numberCell pos (wordValue h ok seen)) (word_range _)
  · contradiction

theorem addr (used : C.Views.SpanCopy.index w p ed d e) :
    WordVal (lookup w.vars (board s j i b ed)) e ((j.side d).pos i) := by
  rcases used with direct | saved
  · exact (h.on ok b).offset direct
  · exact tagged h ok saved

theorem sample (use_ : byte w ed e) : WordVal (lookup w.vars (board s j i b ed)) e b.toUInt64 := by
  rcases use_ with direct | widened
  · exact tagged h ok direct
  · split at widened
    · exact SpanCopy.widened h ok widened
    · contradiction

omit ok
private theorem At.sizeAt (d) : getView w.vars s (p.side d).view = some (j.side d).data := by
  have pos : view? w.vars (p.side d).view = some (a.toFields.side d) := by
    cases d
    · exact a.positions.2.1
    · exact readonly a.positions.2.2.1
  simp [getView,pos,h.region]

include ok
theorem permit (use_ : accesses w p ed d g t) (lt_ : (j.side d).pos i < (j.side d).data.len) :
    enabled (lookup w.vars (board s j i b ed)) g = some true := by
  rcases use_.2.2 with rfl | rfl
  · rfl
  · have lhs := addr (b:=b) h ok use_.2.1
    have len := sizeField ((h.on ok b).sizeAt d)
    rw [←use_.1] at len
    have test_ : C.Views.test (lookup w.vars (board s j i b ed)) (inside t) = some (decide ((j.side d).pos i < (j.side d).data.len)) :=
      condition ((asWord lhs).lt (asWord len))
    simp [enabled,test_,lt_]

theorem moves (who : Slot a x k) (from_ : C.Views.SpanCopy.index w p ed d e) :
    (Block.assign x e l).eval w.vars (board s j i b ed) m =
      some (.running ⟨l,board s j i b ((k,.address d)::ed),m⟩) := by
  have amount := integer (addr (b:=b) h ok from_)
  have bound := Nat.lt_of_lt_of_le (word_bound who.1) (h.on ok b).size
  simp [Block.eval,board,amount,Paint.storeSlot who.1 bound,val]

theorem takes (who : Slot a x k false) (from_ : accesses w p ed false g t) (act : t.action = .load x)
    (inside_ : j.src.pos i < j.src.data.len) (seen : j.src.data.load? m (j.src.pos i) = some b) :
    (Block.byte g t).eval w.vars (board s j i b ed) m =
      some (.running ⟨t.success,board s j i b ((k,.sample)::ed),m⟩) := by
  have allowed := permit (b:=b) h ok from_ inside_
  have index_ : value (lookup w.vars (board s j i b ed)) t.index = some (j.src.pos i) := integer (addr (d:=false) (b:=b) h ok from_.2.1)
  have view_ : getView w.vars (board s j i b ed) t.view = some j.src.data := by rw [from_.1]; exact (h.on ok b).view false
  have bound := Nat.lt_of_lt_of_le (number_bound who.1) (h.on ok b).size
  have put := put_octet who.1 bound b
  simp [Block.eval,board,C.Views.access,view_,act,index_,allowed,seen,put,val,slot]

theorem saves (to_ : accesses w p ed true g t) (act : t.action = .store e) (from_ : byte w ed e)
    (inside_ : j.dst.pos i < j.dst.data.len) (seen : j.dst.data.store? m (j.dst.pos i) b = some out) :
    (Block.byte g t).eval w.vars (board s j i b ed) m =
      some (.running ⟨t.success,board s j i b ed,out⟩) := by
  have allowed := permit (b:=b) h ok to_ inside_
  have index_ : value (lookup w.vars (board s j i b ed)) t.index = some (j.dst.pos i) := integer (addr (d:=true) (b:=b) h ok to_.2.1)
  have view_ : getView w.vars (board s j i b ed) t.view true = some j.dst.data := by rw [to_.1]; exact (h.on ok b).view true
  have val_ := integer (sample (b:=b) h ok from_)
  simp [Block.eval,C.Views.access,view_,act,index_,allowed,val_,seen]

end ViveProofs.Renderer.Views.SpanCopy
