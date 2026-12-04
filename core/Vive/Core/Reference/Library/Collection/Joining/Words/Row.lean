-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Words.Model

/-! The row path appends one complete separator and one
    complete original row. Both fit in the reserved result by
    the length of the unprocessed suffix. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining
namespace Words

namespace RowsPath
variable {r : Request} {ys : List Value} {i k : Nat} {x : Row}
local notation "op" => runOp (policy r)
local notation "m" => mem r
def vec (x : Row) := some (Value.reference (Dense.box x))
def range_ (x : Row) := some (Store.slice x.items.toSubarray)
def loaned (r : Request) (ys i k) (x : Row) := work r ys i k none none (vec x)
def opened (r : Request) (ys i) (x : Row) := work r ys i (size x) none none (vec x) (range_ x)
theorem test (h : i≤count r) : op (work r ys i k) m (.cmp .lt (.reg 10) (.reg 9))=
    .ok ⟨decide (i<count r),work r ys i k,m⟩ := by
  rw [←cmp_lt (Nat.lt_of_le_of_lt h r.rows.small) r.rows.small];rfl
theorem first (h : i<2^64) :
    op (work r ys i k) m (.cmp .eq (.reg 10) (.lit 0))=.ok ⟨decide (i=0),work r ys i k,m⟩ := by
  rw [←equal h (by decide : 0<2^64)];rfl
theorem current (orig : r.rows.entries.drop i=x::ls) :
    op (work r ys i k) m (.borrowCell 6 0 (.reg 10))=.ok ⟨true,loaned r ys i k x,m⟩ := by
  let st := work r ys i k
  have src : liveAt st 0=.ok (held false (Store.raw (f:=.slice) r.rows.data)) := rfl
  have arg : readArg st (.reg 10)=.ok i.toUInt64 := rfl
  have fit := Nat.lt_trans (r.rows.below orig) r.rows.small
  change op st _ _=_
  rw [borrow (k:=.slice) (d:=r.rows.data) (share:=false) rfl src arg,UInt64.toNat_ofNat_of_lt' fit]
  change borrowed _ _ _ (r.rows.data[i]?)=_
  rw [r.rows.head orig];rfl
theorem measure :
    op (loaned r ys i k x) m (.len 11 6)=.ok ⟨true,loaned r ys i (size x) x,m⟩ := rfl
theorem window (h : size x<2^64) :
    op (loaned r ys i (size x) x) m (.openSlice 7 6 (.lit 0) (.reg 11))=.ok ⟨true,opened r ys i x,m⟩ := by
  let st := loaned r ys i (size x) x
  have src : liveAt st 6=.ok (.reference (.buffer x.cap x.items)) := rfl
  have n : readArg st (.reg 11)=.ok (size x).toUInt64 := rfl
  have z : readArg st (.lit 0)=.ok 0 := rfl
  change op st _ _=_
  simp only [runOp,src,n,z,UInt64.toNat_ofNat_of_lt' h,bind,Except.bind,pure,Except.pure]
  simp [Span.project,Array.toSubarray,Subarray.size,size,opened,range_,Store.slice];rfl
theorem add (h : ys.length+size x≤size_ r) :
    op (opened r ys i x) m (.appendSlice 2 7)=.ok ⟨true,opened r (ys++x.items.toList) i x,m⟩ := by
  let st := opened r ys i x
  have src : liveAt st 7=.ok (Store.slice x.items.toSubarray) := rfl
  have buf : liveAt st 2=.ok (r.vector true ys) := rfl
  have room : ys.length+x.items.toSubarray.size≤size_ r := by simpa [Array.toSubarray,Subarray.size] using h
  have eq : cells x.items.toSubarray=x.items.toList := by simp [cells,IndexedBuffer.materialize,Array.toSubarray]
  change op st _ _=_
  rw [extend buf src room,eq];rfl
theorem close : op (opened r ys i x) m (.drop 7)=.ok ⟨true,loaned r ys i (size x) x,m⟩ := by
  have src : liveAt (opened r ys i x) 7=.ok (Store.slice x.items.toSubarray) := rfl
  simp only [runOp,src,Store.slice,Reference.release,bind,Except.bind,pure,Except.pure];rfl
theorem release_ : op (loaned r ys i k x) m (.drop 6)=.ok ⟨true,work r ys i k,m⟩ := by
  have src : liveAt (loaned r ys i k x) 6=.ok (.reference (Dense.box x)) := rfl
  rw [loan_drop src];rfl
theorem bump : op (work r ys i k) m (.bin .add 10 (.reg 10) (.lit 1))=.ok ⟨true,work r ys (i+1) k,m⟩ := by
  have eq : (i+1).toUInt64=i.toUInt64+1 := by simp
  unfold work val;rw [eq];rfl
end RowsPath
end Words
end Joining

end Vive.Core.Reference.Library.Collection
