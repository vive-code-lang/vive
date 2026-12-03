-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Sliding
import Vive.Core.Reference.Library.Collection.Laws.Iterator

/-! Sliding windows enumerate precisely the in-bounds starting
    positions. The two endpoints move independently, and no
    successful step can repeat a position. -/
namespace Vive.Core.Reference.Library.Collection

namespace Sliding
open Laws
open Iterator (Window current low high)
open Sequence (view)
open Adapter (Diagram)

def width_ (r : Input) := index r width
def positions (r : Input) := view.len r + 1 - width_ r
theorem inRange {r : Input} : i < positions r ↔ i+width_ r ≤ view.len r := by unfold positions; omega
def valid (r : Input) := 0 < width_ r ∧ (current r).valid (positions r)
def all (r : Input) : Window := ⟨0,positions r⟩
def encoded (r : Input) (w : Window) := Value.record [.word w.first.toUInt64,.word w.stop.toUInt64,.word (width_ r).toUInt64]
theorem token_eq (r : Input) (a b : Scalar) : value r (token a b)=encoded r ⟨index r a,index r b⟩ := by
  simp [token,encoded,index,width_]
theorem width_eq (r : Input) : index r width=width_ r := rfl
theorem len_eq (h : bounded view r) : index r len=view.len r := atLength _ _ h
theorem count_eq (h : bounded view r) (w : 0<width_ r) (le : width_ r≤view.len r) :
    index r count=positions r := by
  have sub : index r (len-width)=view.len r-width_ r := by
    rw [Laws.sub r (by rw [width_eq,len_eq h]; exact le),len_eq h,width_eq]
  have sum : index r (len-width)+index r 1<2^64 := by
    unfold bounded at h; rw [sub,atOne]; omega
  unfold count positions; rw [Laws.add r sum,sub,atOne]; omega
theorem create_exact (h : bounded view r) :
    create.spec r = observed r [store view,bits width] 1
      (if width_ r>0 then some [encoded r (all r)] else none) := by
  unfold create; rw [read]
  by_cases w : 0<width_ r
  · by_cases le : width_ r≤view.len r
    · simp [Diagram.eval,yes,width_eq,w,len_eq h,le,token_eq,all,count_eq h w le]
    · have z : positions r=0 := by unfold positions; omega
      simp [Diagram.eval,yes,width_eq,w,len_eq h,le,token_eq,all,z]
  · simp [Diagram.eval,no,width_eq,w]

def fields (r : Input) (w : Window) (got : Option Value) := #[some (view.encode r),some (encoded r w),got]
theorem frame_eq (r : Input) (a b : Scalar) (v : Option Term) :
    interpret r (frame_ a b v) = fields r ⟨index r a,index r b⟩ (v.map (value r)) := by
  simp [frame_,fields,interpret,token_eq]; rfl

def loc (r : Input) (back : Bool) := (current r).pick back 0
def live (r : Input) := decide (index r low < index r high)
def post (r : Input) (back : Bool) := (current r).move back 0
def window (r : Input) (back : Bool) := descriptor view r (loc r back) (loc r back+width_ r)
def expected (r : Input) (back : Bool) : Adapter.Call :=
  let got := if live r then some (window r back) else none
  ⟨fields r (current r) none,r.mem,r.policy,0,live r,fields r (post r back) got,r.mem⟩

private theorem has {r : Input} (lt : live r) : 0 < (current r).remaining := by
  have v : index r low < index r high := of_decide_eq_true lt
  unfold Window.remaining current; dsimp only; omega
private theorem nth {r : Input} (lt : live r) : index r (atEnd back)=loc r back := by
  have v : index r low < index r high := of_decide_eq_true lt
  cases back
  · rfl
  · exact Laws.sub r (by rw [atOne]; omega)
theorem location (h : valid r) (lt : live r) : loc r back + width_ r ≤ view.len r :=
  inRange.mp (Nat.lt_of_lt_of_le ((current r).within (has lt)).2 h.2.2)
private theorem remain (lt : live r) : post r back=(current r).trim back (loc r back) := if_pos (has lt)
private theorem noStep (h : valid r) (miss : ¬live r) : post r back=current r := by
  have v : ¬index r low < index r high := by simpa [live] using miss
  have le : index r low ≤ index r high := h.2.1
  simp [post,Window.move,Window.remaining,current,Window.done,show index r low=index r high by omega]

private theorem result (lt : live r) (t : Term) :
    interpret r (advance back (atEnd back) t)=fields r (post r back) (some (value r t)) := by
  have off := nth (back:=back) lt
  have bound : index r (atEnd back) < index r high := by rw [off]; exact ((current r).within (has lt)).2
  have fit : index r (atEnd back)+index r 1<2^64 := by
    have : index r high <2^64 := (evaluate r high).toNat_lt
    rw [atOne]; omega
  rw [remain lt]
  cases back <;> simp [advance,frame_eq,Window.trim,Laws.add r fit,off,current]

theorem step_exact (h : valid r) : (step back).spec r = expected r back := by
  have empty : interpret r initial=fields r (current r) none := frame_eq ..
  have query : Question.test r (.cmp .lt low high)=live r := rfl
  unfold Contract.spec Contract.answer step expected
  by_cases lt : live r
  · have fits : loc r back+width_ r≤(view.view r).size := location h lt
    simp [Diagram.eval,query,lt,nth lt,width_eq,fits,success,empty,result lt,window]
  · simp [Diagram.eval,query,lt,empty,refuse,noStep h lt]

theorem moves (h : valid r) : (post r back).valid (positions r) ∧ (post r back).remaining=(current r).remaining-1 :=
  (current r).moves h.2 back 0
end Sliding

end Vive.Core.Reference.Library.Collection
