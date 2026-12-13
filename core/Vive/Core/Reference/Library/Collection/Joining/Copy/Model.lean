-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Core.Reference.Library.Collection.Joining.Copy.Code

/-! The general join copies the next row after its separator.
    If every row is empty the result consists of the exact
    number of gaps. These are equal descriptions of one
    sequence when the two paths meet. -/
namespace Vive.Core.Reference.Library.Collection.Joining.Copy

abbrev sep (r : Request) := cells r.sep
abbrev count (r : Request) := r.rows.len
abbrev gaps (r : Request) := count r-1
abbrev width (r : Request) := r.sep.size
abbrev cost (r : Request) := gaps r*width r
abbrev size_ (r : Request) := r.total true
abbrev xs (r : Request) := r.xs true
abbrev output (r : Request) := r.args true (r.vector true (xs r))
abbrev mem (r : Request) := r.after true
abbrev policy (r : Request) := r.rows.policy
abbrev fits (r : Request) := size_ r<2^64
def copies (r : Request) (k : Nat) := (List.replicate k (sep r)).flatten
theorem one_copy : copies r (k+1)=sep r++copies r k := by rw [copies,List.replicate_succ];rfl
def lead (r : Request) (i : Nat) := if i=0 then [] else sep r
def tail (r : Request) (i : Nat) (rows : List Row) := (if rows.isEmpty then [] else lead r i) ++ contents (sep r) rows
theorem tail_cons : tail r i (x::ls)=lead r i ++ x.items.toList ++ tail r (i+1) ls := by
  cases ls <;> simp [tail,lead,contents,List.append_assoc]
theorem beginning : tail r 0 r.rows.entries=xs r := by simp [tail,lead,xs,Request.xs,Request.gap]
theorem measured (r : Request) : size_ r=weight r.rows.entries+cost r := by
  simp only [size_,Request.total,Request.xs,length_,Request.gap,↓reduceIte,extent]
theorem allGaps (r : Request) (e : size_ r=cost r) : xs r=copies r (gaps r) := by
  have z : weight r.rows.entries=0 := by have := measured r;omega
  have all (ls : List Row) (h : weight ls=0) : contents (sep r) ls=copies r (ls.length-1) := by
    induction ls with
    | nil => rfl
    | cons x ls ih =>
      rw [weight] at h
      have hit : x.items.toList=[] := List.length_eq_zero_iff.mp (by rw [Array.length_toList];unfold size at h;omega)
      rw [contents,hit,List.nil_append,ih (by omega)]
      cases ls
      · rfl
      · simp [one_copy]
  exact all r.rows.entries z
theorem fitsGap (r : Request) : gaps r<2^64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.rows.small
theorem fitsCost (h : fits r) : cost r<2^64 := by have := measured r;unfold fits at h;omega
theorem space (r : Request) (ys more end_ : List Value) (h : ys++more++end_=xs r) : ys.length+more.length≤size_ r := by
  have := congrArg List.length h
  change _≤(xs r).length
  simp only [List.length_append] at this;omega
def slots (r : Request) (dest i k : Option Value) (inner source : Option Value := none) :=
  #[some r.rows.value,some (Store.slice r.sep),dest,val (width r),val (size_ r),val (count r),
    if count r = 0 then none else val (gaps r),if count r = 0 then none else val (cost r),
    none,i,inner,source,k]
def work (r : Request) (dest : List Value) (i : Nat) (k : Option Value) (inner source : Option Value := none) :=
  slots r (some (r.vector true dest)) (val i) k inner source
def frame (r : Request) := slots r (some (r.vector true [])) none none
theorem done (s : Reader p q) :
    Returns p (policy r) 1 ⟨q,26,work r (xs r) i k⟩ (mem r) true (output r) (mem r) :=
  ⟨_,ret (s.body.site 26),rfl⟩
theorem extend (buf : liveAt st 2=.ok (r.vector true ys)) (src : liveAt st j=.ok (Store.slice view))
    (h : ys.length+view.size≤size_ r) :
    runOp (policy r) st (mem r) (.appendSlice 2 j)=
      .ok ⟨true,st.set! 2 (some (r.vector true (ys++cells view))),mem r⟩ := by
  change liveAt st 2=.ok (.buffer (size_ r) ys.toArray) at buf
  change liveAt st j=.ok (.slice view.array view.start view.stop) at src
  rw [appendSlice_at buf src,Store.unpack]
  simp [h,Request.vector,cells,←List.append_toArray,size_]
theorem appended (h : ys.length+width r≤size_ r) :
    runOp (policy r) (work r ys i k) (mem r) (.appendSlice 2 1)=
      .ok ⟨true,work r (ys++sep r) i k,mem r⟩ := by
  let st := work r ys i k
  have src : liveAt st 1=.ok (Store.slice r.sep) := rfl
  have buf : liveAt st 2=.ok (r.vector true ys) := rfl
  change runOp _ st _ _=_
  rw [extend buf src h];rfl
end Vive.Core.Reference.Library.Collection.Joining.Copy
