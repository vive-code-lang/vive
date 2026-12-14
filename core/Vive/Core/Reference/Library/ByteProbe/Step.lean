-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteProbe.Model

namespace Vive.Core.Reference.Library.ByteProbe
open Machine
open WordMap.KeyForm (hash)
variable {K : Type} [WordMap.KeyForm K] {E : CheckedProc → Type}

variable (x : Input K) {m : Mode}

theorem borrow {hash inc : Option Value} (i : Nat) (h : i<2^64) (y : Option (WordMap.Pair K)) (row : x.table.at? i=y)
    (arg : readArg (x.row m i none hash inc) a=.ok i.toUInt64) :
    runOp x.r.policy (x.row m i none hash inc) x.r.mem (.borrowCell m.bucket m.source a)=
      .ok ⟨y.isSome,x.row m i y hash inc,x.r.mem⟩ := by
  have src : liveAt (x.row m i none hash inc) m.source=
      .ok (.reference (.indexed x.table.len x.buckets)) := by cases m <;>rfl
  simp only [runOp,arg,src,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' h,Input.buckets_at,row]
  cases m <;>cases y <;>rfl

variable (c : Certificate K E m p q) {i : Nat} {y : WordMap.Pair K}
include c
theorem inspect (hit : x.table.at? i=some y) :
    run p x.r.policy q x.r.mem (fuel+3) (m.pc 11) (x.row m i none h inc) =
      run p x.r.policy q x.r.mem fuel (if hash y.key=hash x.key then m.pc 2 else m.pc 8)
        (x.row m i y (word (hash y.key)) inc) := by
  let here := x.row m i none h inc
  let a := x.row m i y h inc
  let b := x.row m i y (word (hash y.key)) inc
  have fit := Nat.lt_trans (WordMap.Table.inside hit) x.layout.fits
  have point : readArg here (.reg m.index)=.ok i.toUInt64 := by cases m <;>rfl
  have read_ : runOp x.r.policy a x.r.mem (.scalar 9 (.project m.bucket ⟨true,[0]⟩))=
      .ok ⟨true,b,x.r.mem⟩ := by cases m <;>rfl
  have cmp : runOp x.r.policy b x.r.mem (.cmp .eq (.reg 9) (.reg m.hash))=
      .ok ⟨hash y.key==hash x.key,b,x.r.mem⟩ := by cases m <;>rfl
  calc
    _ = run p x.r.policy q x.r.mem (fuel+2) (m.pc 0) a :=
      step (c.site 11) (borrow x i fit y hit point)
    _ = run p x.r.policy q x.r.mem (fuel+1) (m.pc 1) b := step (c.site 0) read_
    _ = run p x.r.policy q x.r.mem fuel (if hash y.key==hash x.key then m.pc 2 else m.pc 8) b :=
      step (c.site 1) cmp
    _ = _ := by simp only [beq_iff_eq];rfl

theorem forward (lt : i<x.table.width) :
    run p x.r.policy q x.r.mem (fuel+3) (m.pc 8) (x.row m i y h inc) =
      run p x.r.policy q x.r.mem fuel (m.pc 11) (x.row m (WordMap.next x.table.width i) none h (word (i.toUInt64+1))) := by
  let z := word (i.toUInt64+1)
  let a := x.row m i none h inc
  let b := x.row m i none h z
  let d := x.row m (WordMap.next x.table.width i) none h z
  have drop : runOp x.r.policy (x.row m i y h inc) x.r.mem (.drop m.bucket)=.ok ⟨true,a,x.r.mem⟩ := by
    cases m <;>change Except.ok (Effect.mk true a (release (.reference (x.record y)) x.r.mem)) = _ <;>rw [release]
  have add : runOp x.r.policy a x.r.mem (.bin .add 12 (.reg m.index) (.lit 1))=.ok ⟨true,b,x.r.mem⟩ := by cases m <;>rfl
  have mask : runOp x.r.policy b x.r.mem (.bin .band m.index (.reg 12) (.reg m.mask))=.ok ⟨true,d,x.r.mem⟩ := by
    unfold d Input.row
    rw [←WordMap.next_op x.layout lt];cases m <;>rfl
  exact (step (c.site 8) drop).trans ((step (c.site 9) add).trans (step (c.site 10) mask))

end Vive.Core.Reference.Library.ByteProbe
