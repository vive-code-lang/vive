-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Lookup.Code
import Vive.Core.Reference.Library.Body

/-! The same source descriptor supplies the row loan for
    either method. Advancing an empty row switches to the
    separator at the next boundary in the paired method. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining
namespace Lookup

variable {s : Context} {u : Point} {m : Bool} {x : Row}
local notation "op" => runOp s.policy
theorem resident (h : s.src.rows.data[u.row]?=some (Dense.box x)) (b : u.row<2^64) :
    op (s.work m u) s.mem (readRow m)=.ok ⟨true,s.work m u (held x),s.mem⟩ := by
  let f := s.work m u
  have t : liveAt f 0=.ok (Collection.held false (Store.raw (f:=.slice) s.src.rows.data)) := by cases m <;> rfl
  have idx : readArg f (.reg (index_ m))=.ok u.row.toUInt64 := by cases m <;> rfl
  change op f _ _=_
  rw [readRow,borrow (k:=.slice) (d:=s.src.rows.data) (share:=false) rfl t idx,UInt64.toNat_ofNat_of_lt' b]
  change borrowed _ _ _ (s.src.rows.data[u.row]?)=_
  rw [h]; cases m <;> rfl
theorem item (b : u.col<2^64) :
    op (s.work m u (held x)) s.mem (readItem m)=
      .ok ⟨(x.items.toList[u.col]?).isSome,s.work m u (held x) ((x.items.toList[u.col]?).map Value.reference),s.mem⟩ := by
  let f := s.work m u (held x)
  have t : liveAt f (inner m)=.ok (Collection.held true (Store.raw (f:=.buffer) (x.cap,x.items))) := by cases m <;> rfl
  have idx : readArg f (.reg (col_ m))=.ok u.col.toUInt64 := by cases m <;> rfl
  change op f _ _=_
  rw [readItem,borrow (k:=.buffer) (d:=(x.cap,x.items)) (share:=true) rfl t idx,UInt64.toNat_ofNat_of_lt' b]
  change borrowed _ _ _ ((x.items.toSubarray)[u.col]?)=_
  have eq : (x.items.toSubarray)[u.col]?=x.items.toList[u.col]? := by rw [Store.denseGet];simp
  rw [eq]; cases x.items.toList[u.col]? <;> cases m <;> rfl
theorem separator (b : u.off<2^64) :
    op (s.work true u) s.mem (.borrowCell 4 1 (.reg 13))=
      .ok ⟨((cells s.src.sep)[u.off]?).isSome,s.work true u none (((cells s.src.sep)[u.off]?).map Value.reference),s.mem⟩ := by
  let f := s.work true u
  have t : liveAt f 1=.ok (Collection.held false (Store.raw (f:=.slice) s.src.sep)) := rfl
  have idx : readArg f (.reg 13)=.ok u.off.toUInt64 := rfl
  change op f _ _=_
  rw [borrow (k:=.slice) (d:=s.src.sep) (share:=false) rfl t idx,UInt64.toNat_ofNat_of_lt' b]
  change borrowed _ _ _ (s.src.sep[u.off]?)=_
  rw [←getCell]; cases (cells s.src.sep)[u.off]? <;> rfl
theorem release_ : op (s.work m u (held x) v) s.mem (.drop (inner m))=.ok ⟨true,s.work m u none v,s.mem⟩ := by
  have t : liveAt (s.work m u (held x) v) (inner m)=.ok (.reference (Dense.box x)) := by cases m <;> rfl
  simp only [runOp,t,Reference.release,bind,Except.bind,pure,Except.pure]
  cases m <;> rfl
theorem move : op (s.work m u) s.mem (next m)=.ok ⟨true,s.work m u.bump,s.mem⟩ := by
  have eq : (u.row+1).toUInt64=u.row.toUInt64+1 := by simp
  unfold Context.work Point.bump val; rw [eq];cases m <;> rfl
theorem col : op (s.work m u.bump) s.mem (.set (col_ m) (.lit 0))=.ok ⟨true,s.work m u.zero,s.mem⟩ := by cases m <;> rfl
theorem reset : op (s.work true u.zero) s.mem (.set 13 (.lit 0))=.ok ⟨true,s.work true u.reset,s.mem⟩ := rfl
theorem openGap : op (s.work true u.reset) s.mem (.set 11 (.lit 1))=.ok ⟨true,s.work true u.nextGap,s.mem⟩ := rfl
theorem openRow : op (s.work true u) s.mem (.set 11 (.lit 0))=.ok ⟨true,s.work true u.nextRow,s.mem⟩ := rfl
end Lookup
end Joining

end Vive.Core.Reference.Library.Collection
