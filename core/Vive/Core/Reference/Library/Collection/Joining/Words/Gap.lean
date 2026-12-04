-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Words.Model

/-! When every row is empty the bulk path appends the
    separator once per inter-row gap. For a single-word
    separator its scalar projection is reused across puts. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining
namespace Words

namespace Gaps
variable {r : Request} {i : Nat} {ys : List Value} {w : UInt64}
local notation "m" => mem r
local notation "op" => runOp (policy r)
def gaps_ (r : Request) (ys : List Value) (i) (u : Option UInt64) :=
  work r ys i (cost r) (u.map Value.word)
def slot (r : Request) (ys : List Value) (i) (w : UInt64) :=
  work r ys i (cost r) (word w) none none none (word w)
def widthOne (r : Request) := width r=1
def singleton (r : Request) (w : UInt64) := sep r=[.word w]
theorem unique (one : widthOne r) (copy : words r) : ∃ v,singleton r v := by
  have h : (sep r).length=1 := (extent r.sep).trans one
  cases eq : sep r with
  | nil => simp [eq] at h
  | cons v vs =>
    obtain ⟨x,hx⟩ := copy v (by simp [eq])
    have empty : vs=[] := by simpa [eq] using h
    exact ⟨x,by simp [singleton,eq,hx,empty]⟩
theorem small : op (frame r) m (.cmp .eq (.reg 8) (.lit 1))=.ok ⟨decide (width r=1),frame r,m⟩ := by
  rw [←equal r.bound (by decide : 1<2^64)];rfl
def borrowed (r : Request) (v : Option Value) (w : UInt64) :=
  work r [] (gaps r) (cost r) v (some (.reference (.word w)))
theorem fetch (one : singleton r w) : op (frame r) m (.borrowCell 5 1 (.lit 0))=.ok ⟨true,borrowed r none w,m⟩ := by
  have sep_ : liveAt (frame r) 1=.ok (held false (Store.raw (f:=.slice) r.sep)) := rfl
  have idx : readArg (frame r) (.lit 0)=.ok 0 := rfl
  rw [borrow (k:=.slice) (d:=r.sep) (share:=false) rfl sep_ idx]
  change Collection.borrowed _ _ _ (r.sep[0]?)=_
  have eq : (cells r.sep)=[Value.word w] := one
  rw [←getCell,eq];rfl
theorem project : op (borrowed r none w) m (.scalar 4 (.project 5 ⟨true,[]⟩))=
    .ok ⟨true,borrowed r (word w) w,m⟩ := rfl
theorem drop_ : op (borrowed r (word w) w) m (.drop 5)=.ok ⟨true,gaps_ r [] (gaps r) (some w),m⟩ := by
  have ref_ : liveAt (borrowed r (word w) w) 5=.ok (.reference (.word w)) := rfl
  rw [loan_drop ref_];rfl
theorem set : op (gaps_ r ys i (some w)) m (.set 12 (.reg 4))=.ok ⟨true,slot r ys i w,m⟩ := rfl
theorem push (v : singleton r w) (room : ys.length+width r≤size_ r) : op (slot r ys i w) m (.put 2 12)=
    .ok ⟨true,gaps_ r (ys++sep r) i (some w),m⟩ := by
  have len : width r=1 := by rw [show width r=(sep r).length from (extent _).symm,v];rfl
  have buf : readBuffer (slot r ys i w) 2=.ok (size_ r,ys.toArray) := rfl
  have val_ : liveAt (slot r ys i w) 12=.ok (.word w) := rfl
  have lt : ¬ys.toArray.size≥size_ r := by simp only [List.size_toArray];omega
  have arr : ys.toArray.push (.word w)=(ys++sep r).toArray := by rw [v]; simp
  simp only [runOp,buf,val_,lt,arr,↓reduceIte,bind,Except.bind,pure,Except.pure];rfl
theorem end_ (h : i<2^64) :
    op (gaps_ r ys i u) m (.cmp .eq (.reg 10) (.lit 0))=.ok ⟨decide (i=0),gaps_ r ys i u,m⟩ := by
  rw [←equal h (by decide : 0<2^64)];rfl
theorem less : op (gaps_ r ys (i+1) u) m (.bin .sub 10 (.reg 10) (.lit 1))=.ok ⟨true,gaps_ r ys i u,m⟩ := by
  have a : readArg (gaps_ r ys (i+1) u) (.reg 10)=.ok (i+1).toUInt64 := rfl
  have b : readArg (gaps_ r ys (i+1) u) (.lit 1)=.ok 1 := rfl
  have sub : IR.Bin.sub.eval (i+1).toUInt64 1=i.toUInt64 := by simp [IR.Bin.eval]
  simp only [runOp,a,b,sub,bind,Except.bind,pure,Except.pure];rfl
end Gaps
end Words
end Joining

end Vive.Core.Reference.Library.Collection
