-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteProbe.Walk

namespace Vive.Core.Reference.Library.ByteProbe
open Machine
variable {K : Type} [WordMap.KeyForm K] {E : CheckedProc → Type}
variable (x : Input K) {m : Mode} (c : Certificate K E m p q)

def stand (x : Input K) (m : Mode) := x.row m x.search.origin none
def before (x : Input K) (m : Mode) := (stand x m).set! m.index none

private theorem noPosition (c : Certificate K E .position p q) (n : Nat) :
    run p x.r.policy q x.r.mem n 20 (stand x .position) =
      run p x.r.policy q x.r.mem n 24 (stand x .position) := by
  cases n with
  | zero => rfl
  | succ n =>
    let f := stand x .position
    have end_ : runOp x.r.policy f x.r.mem (.endLoans [5])=.ok ⟨true,f.set! 5 none,x.r.mem⟩ := rfl
    exact (step (c.body.site 20) end_).trans (step (c.body.site 24) end_).symm

include c in
private theorem enter (n : Nat) :
    run p x.r.policy q x.r.mem n (m.choose 3 4) (stand x m) =
      run p x.r.policy q x.r.mem n (m.pc 11) (stand x m) := by
  cases n with
  | zero => rfl
  | succ n =>
    let i := x.search.origin
    let f := stand x m
    let y := x.table.at? i
    have fit : i<2^64 := x.fit
    have a : readArg f (.reg (m.choose 8 7))=.ok i.toUInt64 := by cases m <;>rfl
    have b : readArg f (.reg m.index)=.ok i.toUInt64 := by cases m <;>rfl
    have first := borrow x i fit y rfl a
    have again := borrow x i fit y rfl b
    cases m with
    | borrow => exact (step (c.body.site 3) first).trans (step (c.site 11) again).symm
    | position =>
      have e := step (p:=p) (n:=n) (c.body.site 4) first
      have l := step (p:=p) (n:=n) (c.site 11) again
      cases h : y with
      | some u => rw [h] at e l;exact e.trans l.symm
      | none => rw [h] at e l;exact e.trans ((noPosition x c n).trans l.symm)

include c in
theorem starts (walk : x.reaches m p q cost x.search.origin) : x.finishes m p (cost+1) ⟨q,m.choose 2 3,before x m⟩ := by
  have ready := Returns.before (walk none none) (enter x c (cost))
  have init : runOp x.r.policy (before x m) x.r.mem (.set m.index (.reg (m.choose 8 7)))=
      .ok ⟨true,stand x m,x.r.mem⟩ := by cases m <;>rfl
  cases m
  · exact ready.before (step (c.body.site 2) init)
  · exact ready.before (step (c.body.site 3) init)

end Vive.Core.Reference.Library.ByteProbe
