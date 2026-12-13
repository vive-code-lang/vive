-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Copy.Model

/-! The row path appends one complete separator and one
    complete original row. Both fit in the reserved result by
    the length of the unprocessed suffix. -/
namespace Vive.Core.Reference.Library.Collection.Joining.Copy

namespace RowsPath
variable {r : Request} {ys : List Value} {i : Nat} {k : Option Value} {x : Row}
local notation "op" => runOp (policy r)
local notation "m" => mem r
def vec (x : Row) := some (Value.reference (Dense.box x))
def range_ (x : Row) := some (Store.slice x.items.toSubarray)
def loaned (r : Request) (ys i k) (x : Row) := work r ys i k (vec x)
def opened (r : Request) (ys i) (x : Row) := work r ys i (val (size x)) (vec x) (range_ x)
theorem test (h : i≤count r) : op (work r ys i k) m (.cmp .lt (.reg 9) (.reg 5))=
    .ok ⟨decide (i<count r),work r ys i k,m⟩ := by
  rw [←cmp_lt (Nat.lt_of_le_of_lt h r.rows.small) r.rows.small];rfl
theorem first (h : i<2^64) :
    op (work r ys i k) m (.cmp .eq (.reg 9) (.lit 0))=.ok ⟨decide (i=0),work r ys i k,m⟩ := by
  rw [←equal h (by decide : 0<2^64)];rfl
theorem current (orig : r.rows.entries.drop i=x::ls) :
    op (work r ys i k) m (.borrowCell 10 0 (.reg 9))=.ok ⟨true,loaned r ys i k x,m⟩ := by
  exact r.rows.loan (s:=work r ys i k) (dst:=10) (idx:=9) orig rfl rfl
theorem measure :
    op (loaned r ys i k x) m (.len 12 10)=.ok ⟨true,loaned r ys i (val (size x)) x,m⟩ := rfl
theorem window (h : size x<2^64) :
    op (loaned r ys i (val (size x)) x) m (.openSlice 11 10 (.lit 0) (.reg 12))=.ok ⟨true,opened r ys i x,m⟩ := by
  let st := loaned r ys i (val (size x)) x
  have src : liveAt st 10=.ok (.reference (.buffer x.cap x.items)) := rfl
  have n : readArg st (.reg 12)=.ok (size x).toUInt64 := rfl
  have z : readArg st (.lit 0)=.ok 0 := rfl
  change op st _ _=_
  simp only [runOp,src,n,z,UInt64.toNat_ofNat_of_lt' h,bind,Except.bind,pure,Except.pure]
  simp [Span.project,Array.toSubarray,Subarray.size,size,opened,range_,Store.slice];rfl
theorem add (h : ys.length+size x≤size_ r) :
    op (opened r ys i x) m (.appendSlice 2 11)=.ok ⟨true,opened r (ys++x.items.toList) i x,m⟩ := by
  let st := opened r ys i x
  have src : liveAt st 11=.ok (Store.slice x.items.toSubarray) := rfl
  have buf : liveAt st 2=.ok (r.vector true ys) := rfl
  have room : ys.length+x.items.toSubarray.size≤size_ r := by simpa [Array.toSubarray,Subarray.size] using h
  have eq : cells x.items.toSubarray=x.items.toList := by simp [cells,IndexedBuffer.materialize,Array.toSubarray]
  change op st _ _=_
  rw [extend buf src room,eq];rfl
theorem close : op (opened r ys i x) m (.drop 11)=.ok ⟨true,loaned r ys i (val (size x)) x,m⟩ := by
  have src : liveAt (opened r ys i x) 11=.ok (Store.slice x.items.toSubarray) := rfl
  simp only [runOp,src,Store.slice,Reference.release,bind,Except.bind,pure,Except.pure];rfl
theorem release_ : op (loaned r ys i k x) m (.drop 10)=.ok ⟨true,work r ys i k,m⟩ := by
  exact loan_drop (show liveAt (loaned r ys i k x) 10 = .ok (.reference (Dense.box x)) by rfl)
theorem bump : op (opened r ys i x) m (.bin .add 9 (.reg 9) (.lit 1))=.ok ⟨true,opened r ys (i+1) x,m⟩ := by
  have eq : (i+1).toUInt64=i.toUInt64+1 := by simp
  unfold opened work val;rw [eq];rfl
end RowsPath
end Vive.Core.Reference.Library.Collection.Joining.Copy
