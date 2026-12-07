-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Capacity
import Vive.Core.Reference.Library.Call

/-! The selected doubling loop finds the minimum usable backing or refuses
    on exhaustion. No doubling crosses the top layout 2^63. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Buckets
open Machine Capacity

private def roomCode : List Instr :=
  [.step (.bin .shr 2 (.reg 0) (.lit 2)) 1 1, .step (.bin .sub 1 (.reg 0) (.reg 2)) 2 2, .ret true]

private abbrev Live (q : CheckedProc) := PLift (Body q roomCode 1)

private theorem Live.measures (c : Live q) (fit : n < 2^64) :
    Returns p policy 3 (frame q #[word n.toUInt64,none]) m true #[word n.toUInt64,word (room n).toUInt64] m := by
  let tmp := word (n.toUInt64 >>> 2)
  let s := #[word n.toUInt64,none,tmp]
  let out := #[word n.toUInt64,word (room n).toUInt64,tmp]
  have sub : runOp policy s m (.bin .sub 1 (.reg 0) (.reg 2)) = .ok ⟨true,out,m⟩ := by
    unfold out
    rw [←room_op fit]; rfl
  refine ⟨out,?_,rfl⟩
  rw [frame,entry_vacant_locals c.down.vacant]
  calc
    _ = run p policy q m 2 1 s := step (ok := true) (c.down.site 0) rfl
    _ = run p policy q m 1 2 out := step (c.down.site 1) sub
    _ = _ := ret (c.down.site 2)

private def code (callee : String) : List Instr :=
  [.step (.set 2 (.reg 1)) 1 1,
   .step (.call callee [] [0,3] []) 2 10,
   .step (.set 4 (.reg 3)) 3 3, .step (.clear 3) 4 4,
   .step (.cmp .le (.reg 1) (.reg 4)) 5 6, .ret true,
   .step (.cmp .le (.reg 0) (.lit 9223372036854775807)) 7 10,
   .step (.bin .add 0 (.reg 0) (.reg 0)) 8 8,
   .step (.select .lt 0 (.reg 0) (.lit 8) (.lit 8) (.reg 0)) 9 9,
   .jump 0,.ret false]

structure Certificate (p : Checked) (q : CheckedProc) where
  worker : Worker p Live
  body : Body q (code worker.name) 3

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let w ← Worker.find? p q 1 (fun t => body? t roomCode 1)
  let b ← body? q (code w.name) 3
  return ⟨w,b.down⟩

def args (base need : Nat) := #[word base.toUInt64,word need.toUInt64]
def output (opt : Option Nat) (need : Nat) := args (opt.getD largest) need

private def slots (base need : Nat) (tmp : Option Value × Option Value) :=
  #[word base.toUInt64,word need.toUInt64,tmp.1,none,tmp.2]

private abbrev counted (n need : Nat) := slots n need (word need.toUInt64,word (room n).toUInt64)

variable {n need : Nat}

private theorem test (c : Certificate p q) (fit : n < 2^64) (request : need < 2^64)
    (rest : Returns p policy fuel ⟨q,if need ≤ room n then 5 else 6,counted n need⟩ m ok out m) :
    Returns p policy (fuel+8) ⟨q,0,slots n need tmp⟩ m ok out m := by
  let s := counted n need
  let ready := slots n need (word need.toUInt64,tmp.2)
  let result := word (room n).toUInt64
  let raw := ready.set! 3 result
  let copied := raw.set! 4 result
  have test_ : runOp policy s m (.cmp .le (.reg 1) (.reg 4)) = .ok ⟨decide (need ≤ room n),s,m⟩ := by
    rw [←cmp_le request (show room n < 2^64 by unfold room; omega)]
    rfl
  have branch : Returns p policy (fuel+1) ⟨q,4,s⟩ m ok out m :=
    rest.before (by simpa only [decide_eq_true_eq] using step (p := p) (n := fuel) (c.body.site 4) test_)
  have cleared : Returns p policy (fuel+2) ⟨q,3,copied⟩ m ok out m :=
    branch.before (step (ok := true) (c.body.site 3) rfl)
  have saved : Returns p policy (fuel+3) ⟨q,2,raw⟩ m ok out m :=
    cleared.before (step (ok := true) (c.body.site 2) rfl)
  have worker_ := Live.measures (p := p) (policy := policy) (m := m) c.worker.cert fit
  have call : Returns p policy (3+1+(fuel+3)) ⟨q,1,ready⟩ m ok out m :=
    c.worker.call (c.body.site 1) rfl worker_ (Nat.le_refl _) rfl saved
  rw [show 3+1+(fuel+3) = fuel+7 by omega] at call
  exact call.before (step (ok := true) (c.body.site 0) rfl)

private theorem guard_ (i : Nat) (legal : i ≤ 61) :
    IR.Cmp.le.eval (level i).toUInt64 9223372036854775807 = decide (i < 61) := by
  have fit := (layout i legal).fits
  have lt := level_lt i 61
  change level i < 2^63 ↔ _ at lt
  change IR.Cmp.le.eval (level i).toUInt64 (2^63-1 : Nat).toUInt64 = _
  rw [cmp_le fit (by decide : 2^63-1 < 2^64)]
  have : level i ≤ 2^63-1 ↔ i < 61 := by omega
  simp only [this]

private theorem double (c : Certificate p q) (more : i < 61) :
    run p policy q m (fuel+4) 6 (slots (level i) need tmp) =
      run p policy q m fuel 0 (slots (level (i+1)) need tmp) := by
  let n := level i
  let s := slots n need tmp
  let b := slots (n+n) need tmp
  let large := slots (level (i+1)) need tmp
  have cmp := guard_ i (by omega)
  simp only [more,decide_true] at cmp
  have check : runOp policy s m (.cmp .le (.reg 0) (.lit 9223372036854775807)) = .ok ⟨true,s,m⟩ := by
    rw [←cmp]; rfl
  have add : runOp policy s m (.bin .add 0 (.reg 0) (.reg 0)) = .ok ⟨true,b,m⟩ := by
    unfold b slots
    rw [show (n+n).toUInt64 = n.toUInt64+n.toUInt64 from UInt64.ofNat_add ..]; rfl
  have ge := grow i
  have bound : n+n < 2^64 := Nat.lt_of_le_of_lt (ge ▸ Nat.le_max_left ..) (layout (i+1) (by omega)).fits
  have select : runOp policy b m (.select .lt 0 (.reg 0) (.lit 8) (.lit 8) (.reg 0)) =
      .ok ⟨true,large,m⟩ := by
    have cmp2 := cmp_lt bound (by decide : 8 < 2^64)
    change IR.Cmp.lt.eval (n+n).toUInt64 8 = _ at cmp2
    have got : readArg b (.reg 0) = .ok (n+n).toUInt64 := rfl
    have lit : readArg b (.lit 8) = .ok 8 := rfl
    unfold large
    rw [ge]
    by_cases small : n+n < 8
    · rw [Nat.max_eq_right (Nat.le_of_lt small)]
      simp only [runOp,got,lit,bind,Except.bind,cmp2,small,decide_true,↓reduceIte]; rfl
    · rw [Nat.max_eq_left (Nat.le_of_not_gt small)]
      simp only [runOp,got,lit,bind,Except.bind,cmp2,small,decide_false,Bool.false_eq_true,↓reduceIte]; rfl
  calc
    _ = run p policy q m (fuel+3) 7 s := step (c.body.site 6) check
    _ = run p policy q m (fuel+2) 8 b := step (c.body.site 7) add
    _ = run p policy q m (fuel+1) 9 large := step (c.body.site 8) select
    _ = _ := jump (c.body.site 9)

private theorem stop (c : Certificate p q) (ok : Layout n) (request : need < 2^64) (le : need ≤ room n) :
    Returns p policy 9 ⟨q,0,slots n need tmp⟩ m true (args n need) m := by
  apply test (fuel := 1) c ok.fits request
  rw [if_pos le]
  exact ⟨_,ret (c.body.site 5),rfl⟩

private theorem refuse (c : Certificate p q) (request : need < 2^64) (short : ¬need ≤ room largest) :
    Returns p policy 10 ⟨q,0,slots largest need tmp⟩ m false (args largest need) m := by
  apply test (fuel := 2) c (by decide) request
  rw [if_neg short]
  let s := counted largest need
  have cmp_ : runOp policy s m (.cmp .le (.reg 0) (.lit 9223372036854775807)) = .ok ⟨false,s,m⟩ := rfl
  exact ⟨_,(step (c.body.site 6) cmp_).trans (ret (c.body.site 10)),rfl⟩

private theorem loop (c : Certificate p q) (remaining : i+d = 61) (request : need < 2^64) :
    Returns p policy (12*d+10) ⟨q,0,slots (level i) need tmp⟩ m
      (choose (level i) need).isSome (output (choose (level i) need) need) m := by
  induction d generalizing i tmp with
  | zero =>
    have : i = 61 := by omega
    subst i
    change Returns p policy 10 ⟨q,0,slots largest need tmp⟩ m
      (choose largest need).isSome (output (choose largest need) need) m
    by_cases le : need ≤ room largest
    · have ok : Layout largest := layout 61 (by decide)
      rw [sufficient ok le]
      exact (stop c ok request le).extend (by decide)
    · rw [exhausted (show room largest < need by omega)]
      exact refuse c request le
  | succ d ih =>
    have ok := layout i (by omega)
    by_cases le : need ≤ room (level i)
    · rw [sufficient ok le]
      exact (stop c ok request le).extend (by omega)
    rw [advance (Nat.lt_of_not_ge le)]
    apply test (fuel := 12*d+10+4) c ok.fits request
    rw [if_neg le]
    exact (ih (tmp := (word need.toUInt64,word (room (level i)).toUInt64)) (i := i+1) (by omega)).before (double c (by omega))

/-- At most 61 doublings and a final capacity test. -/
def cost := 12 * 61 + 10

theorem Certificate.selects (c : Certificate p q) (base : Layout n) (request : need < 2^64) :
    Returns p policy cost (frame q (args n need)) m (choose n need).isSome (output (choose n need) need) m := by
  obtain ⟨i,le,rfl⟩ := index base
  rw [frame,entry_vacant_locals c.body.vacant]
  have proof := loop (policy := policy) (m := m) (tmp := (none,none)) c (show i + (61-i) = 61 by omega) request
  exact proof.extend (by unfold cost; omega)

end Buckets

end Vive.Core.Reference.Library.WordMap
