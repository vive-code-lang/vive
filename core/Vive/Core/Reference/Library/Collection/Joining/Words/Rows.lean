-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Words.Row

/-! For each untouched row the destination already holds the
    complete joined prefix. The leading separator is omitted
    exactly at the first row. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining
namespace Words

namespace RowsPath
variable {p : Checked} {q : CheckedProc} (b : Reader p q) {r : Request} {i k : Nat} {ys : List Value} {x : Row}
local notation "m" => mem r
local notation "go" => run p (policy r) q m
include b
private theorem readRow (orig : r.rows.entries.drop i=x::ls) (room : ys.length+size x≤size_ r) :
    go (n+8) 25 (work r ys i k)=go n 22 (work r (ys++x.items.toList) (i+1) (size x)) := by
  rw [step (b.body.site 25) (current orig),if_pos rfl,step (b.body.site 26) measure,if_pos rfl,
    step (b.body.site 27) (window (r.rows.resident orig)),if_pos rfl,step (b.body.site 28) (add room),if_pos rfl,
    step (b.body.site 29) close,if_pos rfl,step (b.body.site 30) release_,if_pos rfl,step (b.body.site 31) bump,if_pos rfl]
  exact jump (b.body.site 32)
private theorem gap (within : i<count r) (room : ys.length+(lead r i).length≤size_ r) :
    ∃ t,t≤3 ∧ go (n+t) 22 (work r ys i k)=go n 25 (work r (ys++lead r i) i k) := by
  have take := test (ys:=ys) (k:=k) (Nat.le_of_lt within)
  have test_ := first (r:=r) (ys:=ys) (k:=k) (Nat.lt_trans within r.rows.small)
  rw [decide_eq_true within] at take
  by_cases start : i=0
  · rw [decide_eq_true start] at test_
    rw [lead,if_pos start,List.append_nil]
    exact ⟨2,by decide,(step (b.body.site 22) take).trans (step (b.body.site 23) test_)⟩
  · rw [decide_eq_false start] at test_
    have enough : ys.length+width r≤size_ r := by simpa [lead,start,sep,extent] using room
    rw [lead,if_neg start]
    exact ⟨3,by decide,(step (b.body.site 22) take).trans ((step (b.body.site 23) test_).trans (step (b.body.site 24) (appended enough)))⟩
private theorem all (ls : List Row) (pos : i≤count r) (orig : r.rows.entries.drop i=ls)
    (acc : ys++tail r i ls=xs r) :
    Returns p (policy r) (2+11*ls.length) ⟨q,22,work r ys i k⟩ m true (output r) m := by
  induction ls generalizing ys i k with
  | nil =>
    have end_ : ¬i<count r := by simpa [count,Rows.len] using orig
    have eq : ys=xs r := by simpa [tail,contents] using acc
    subst ys
    have exit := test (ys:=xs r) (k:=k) pos
    rw [decide_eq_false end_] at exit
    have ready : Returns p (policy r) 1 ⟨q,33,work r (xs r) i k⟩ m true (output r) m := done b
    exact ready.before (step (b.body.site 22) exit)
  | cons x ls ih =>
    have live : i<count r := r.rows.below orig
    let prefix_ := ys++lead r i
    have last : prefix_++x.items.toList++tail r (i+1) ls=xs r := by
      rw [tail_cons] at acc; simpa [prefix_,List.append_assoc] using acc
    have sizeRow : prefix_.length+size x≤size_ r := space r _ _ _ last
    have sizeSep : ys.length+(lead r i).length≤size_ r := by simp [prefix_] at sizeRow;omega
    have found := ih (k:=size x) live (r.rows.tail orig) last
    have end_ := found.before (readRow (k:=k) b orig sizeRow)
    obtain ⟨t,h,trip⟩ := gap (k:=k) (n:=(2+11*ls.length)+8) b live sizeSep
    exact (end_.before trip).extend (by simp;omega)
theorem run_ :
    Returns p (policy r) (3+11*count r) ⟨q,21,frame r⟩ m true (output r) m := by
  have t : runOp (policy r) (frame r) m (.set 10 (.lit 0))=.ok ⟨true,work r [] 0 (cost r),m⟩ := rfl
  have last := all (r:=r) (i:=0) (ys:=[]) (k:=cost r) b r.rows.entries (Nat.zero_le _) rfl beginning
  exact (last.before (step (b.body.site 21) t)).extend (by unfold count Rows.len;omega)
end RowsPath
end Words
end Joining

end Vive.Core.Reference.Library.Collection
