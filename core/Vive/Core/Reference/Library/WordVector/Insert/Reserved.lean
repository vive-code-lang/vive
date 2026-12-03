-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Insert.Buffer
import Vive.Core.Reference.Library.Body

/-! Verify the selected insertion loop when the index is in range and
    one more word fits. Its budget counts the suffix being shifted. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Insert.Reserved
open Machine
variable {v : Buffer}

private def code : List Instr :=
  [.step (.len 3 0) 1 1,.step (.capacity 4 0) 2 2,
   .step (.cmp .le (.reg 1) (.reg 3)) 3 11,.step (.cmp .lt (.reg 3) (.reg 4)) 4 11,
   .step (.set 5 (.reg 1)) 5 5,.step (.cmp .lt (.reg 5) (.reg 3)) 6 9,
   .step (.exchange 0 (.reg 5) 2) 7 11,.step (.bin .add 5 (.reg 5) (.lit 1)) 8 8,
   .jump 5,.step (.put 0 2) 10 11,.ret true,.ret false]

abbrev Certificate (q : CheckedProc) := Body q code 3
def certify? [DecidableEq Instr] (proc : CheckedProc) := body? proc code 3
def args (v : Buffer) (i x : UInt64) := #[some v.owner,word i,word x]
def output (v : Buffer) (i : UInt64) := #[some v.owner,word i,none]

private def slots (v : Buffer) (i x : UInt64) (j : Nat) :=
  #[some v.owner,word i,word x,word v.len.toUInt64,word v.cap.toUInt64,word j.toUInt64]

private theorem enter (c : Certificate q) (valid : v.Valid) (at_ : i.toNat ≤ v.len) (spare : v.len < v.cap) :
    run p policy q m (fuel+5) 0 (entrySlots q (args v i x)) = run p policy q m fuel 5 (slots v i x i.toNat) := by
  let first := #[some v.owner,word i,word x,none,none,none]
  let size := first.set! 3 (word v.len.toUInt64)
  let cap := size.set! 4 (word v.cap.toUInt64)
  have len : runOp policy first m (.len 3 0) = .ok ⟨true,size,m⟩ := Buffer.Holds.len_op (.inl rfl)
  have capacity : runOp policy size m (.capacity 4 0) = .ok ⟨true,cap,m⟩ := Buffer.Holds.cap_op (.inl rfl)
  have index : IR.Cmp.le.eval i v.len.toUInt64 = true := by simpa [at_] using cmp_le i.toNat_lt valid.length
  have room : IR.Cmp.lt.eval v.len.toUInt64 v.cap.toUInt64 = true := (cmp_lt valid.length valid.fits).trans (decide_eq_true spare)
  have cmp1 : runOp policy cap m (.cmp .le (.reg 1) (.reg 3)) = .ok ⟨true,cap,m⟩ := by rw [←index]; rfl
  have cmp2 : runOp policy cap m (.cmp .lt (.reg 3) (.reg 4)) = .ok ⟨true,cap,m⟩ := by rw [←room]; rfl
  have set : runOp policy cap m (.set 5 (.reg 1)) = .ok ⟨true,slots v i x i.toNat,m⟩ := by simp only [slots,UInt64.ofNat_toNat]; rfl
  rw [entry_vacant_locals c.vacant]
  exact (step (c.site 0) len).trans ((step (c.site 1) capacity).trans
    ((step (c.site 2) cmp1).trans ((step (c.site 3) cmp2).trans (step (c.site 4) set))))

private theorem advance (c : Certificate q) (valid : v.Valid) (hit : j < v.len) :
    run p policy q m (fuel+4) 5 (slots v i x j) =
      run p policy q m fuel 5 (slots (v.replace j x) i (v.get j) (j+1)) := by
  have lt := Nat.lt_trans hit valid.length
  have ok := (cmp_lt lt valid.length).trans (decide_eq_true hit)
  let before := slots v i x j
  let swap := slots (v.replace j x) i (v.get j) j
  have guard_ : runOp policy before m (.cmp .lt (.reg 5) (.reg 3)) = .ok ⟨true,before,m⟩ := by rw [←ok]; rfl
  have exchange : runOp policy before m (.exchange 0 (.reg 5) 2) = .ok ⟨true,swap,m⟩ := by
    rw [Buffer.exchange (v := v) (i := j.toUInt64) (value := x) rfl rfl rfl,UInt64.toNat_ofNat_of_lt' lt,if_pos hit]
    simp only [swap,slots,Buffer.replace_cap,Buffer.replace_len]; rfl
  have next : runOp policy swap m (.bin .add 5 (.reg 5) (.lit 1)) =
      .ok ⟨true,slots (v.replace j x) i (v.get j) (j+1),m⟩ := by
    rw [slots,show (j+1).toUInt64=j.toUInt64+1 by simp]; rfl
  exact (step (c.site 5) guard_).trans ((step (c.site 6) exchange).trans ((step (c.site 7) next).trans (jump (c.site 8))))

private theorem finish (c : Certificate q) (spare : v.len < v.cap) :
    Returns p policy 3 ⟨q,5,slots v i x v.len⟩ m true (output (v.insert v.len x) i) m := by
  rw [Buffer.insert_end]
  let s := slots v i x v.len
  let t := (s.set! 2 none).set! 0 (some (v.push x).owner)
  have no : IR.Cmp.lt.eval v.len.toUInt64 v.len.toUInt64 = false := by simp [IR.Cmp.eval]
  have guard_ : runOp policy s m (.cmp .lt (.reg 5) (.reg 3)) = .ok ⟨false,s,m⟩ := by rw [←no]; rfl
  have put : runOp policy s m (.put 0 2) = .ok ⟨true,t,m⟩ := Buffer.put (.inl rfl) rfl spare
  exact ⟨t,(step (c.site 5) guard_).trans ((step (c.site 9) put).trans (ret (c.site 10))),rfl⟩

private theorem loop (c : Certificate q) (valid : v.Valid) (spare : v.len < v.cap) (distance : j+n = v.len) :
    Returns p policy (4*n+3) ⟨q,5,slots v i x j⟩ m true (output (v.insert j x) i) m := by
  induction n generalizing v x j with
  | zero =>
    simp only [Nat.add_zero] at distance; rw [distance]; exact finish c spare
  | succ n ih =>
    have hit : j < v.len := by omega
    have rest := ih (x := v.get j) (j := j+1) (valid.replace j x) (by simpa) (by simp; omega)
    rw [Buffer.carried hit x] at rest
    exact rest.before (advance c valid hit)

theorem Certificate.inserts (c : Certificate q) (valid : v.Valid) (at_ : i.toNat ≤ v.len) (spare : v.len < v.cap) :
    Returns p policy (4*(v.len-i.toNat)+8) (frame q (args v i x)) m true (output (v.insert i.toNat x) i) m := by
  have rest := loop (p := p) (policy := policy) (m := m) (i := i) (x := x) c valid spare (Nat.add_sub_of_le at_)
  exact rest.before (enter c valid at_ spare)
end Insert.Reserved

end Vive.Core.Reference.Library.WordVector
