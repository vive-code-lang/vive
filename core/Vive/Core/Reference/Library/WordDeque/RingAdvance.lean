-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Arithmetic

/-! The RingAdvance fragment compares the incremented position with
    capacity. The final advance of a full circuit returns to its head. -/
namespace Vive.Core.Reference.Library.WordDeque.RingAdvance
open Vive.Core Reference Library

theorem follows (head : a<n) (offset : i<n) :
    Cycle.next n (Cycle.after n a i) = Cycle.after n a (i+1) := by
  unfold Cycle.next Cycle.after; split <;> split <;> split <;> omega

theorem select (head : a<n) (offset : i<n) (width : n<2^64)
    (pos : readArg f (.reg k)=.ok ((Cycle.after n a i).toUInt64+1))
    (cap : readArg f (.reg z)=.ok n.toUInt64) :
    runOp pol f m (.select .eq k (.reg k) (.reg z) (.lit 0) (.reg k)) =
      .ok ⟨true,f.set! k (word (Cycle.after n a (i+1)).toUInt64),m⟩ := by
  have h := Cycle.after_lt head offset
  have plus : (Cycle.after n a i).toUInt64+1=(Cycle.after n a i+1).toUInt64 := by simp
  have choice := WordDeque.equals (a:=Cycle.after n a i+1) (by change _<2^64;omega) width
  rw [←follows head offset]
  simp only [runOp,pos,cap,bind,Except.bind,plus,choice,decide_eq_true_eq,Cycle.next]
  by_cases last : Cycle.after n a i+1=n
  · rw [if_pos last,if_pos last];rfl
  · rw [if_neg last,if_neg last,pos,plus];rfl

end Vive.Core.Reference.Library.WordDeque.RingAdvance
