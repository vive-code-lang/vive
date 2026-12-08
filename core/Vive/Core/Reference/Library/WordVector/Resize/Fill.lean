-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Cursor.Buffer
import Vive.Core.Reference.Library.Body

/-! The selected word specialization of extend_to checks the reserved
    capacity, then appends copies until the buffer reaches the target. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Resize.Fill
open Machine
variable {v : Buffer} {n : UInt64}

private def code : List Instr :=
  [.step (.capacity 3 0) 1 1,.step (.cmp .le (.reg 1) (.reg 3)) 2 8,
   .step (.len 4 0) 3 3,.step (.cmp .lt (.reg 4) (.reg 1)) 4 7,
   .step (.set 5 (.reg 2)) 5 5,.step (.put 0 5) 6 8,.jump 2,.ret true,.ret false]

abbrev Certificate (q : CheckedProc) := Body q code 3
def certify? [DecidableEq Instr] (proc : CheckedProc) := body? proc code 3

def args (v : Buffer) (n b : UInt64) := #[some v.owner,word n,word b]
private def slots (v : Buffer) (n b : UInt64) :=
  #[some v.owner,word n,word b,word v.cap.toUInt64,word v.len.toUInt64,none]

private theorem enter (c : Certificate q) (valid : v.Valid) (room : n.toNat ≤ v.cap) :
    run p policy q m (fuel+3) 0 (entrySlots q (args v n b)) = run p policy q m fuel 3 (slots v n b) := by
  let first := #[some v.owner,word n,word b,none,none,none]
  let cap := first.set! 3 (word v.cap.toUInt64)
  have capacity : runOp policy first m (.capacity 3 0) = .ok ⟨true,cap,m⟩ := Buffer.Holds.cap_op (.inl rfl)
  have fits : IR.Cmp.le.eval n v.cap.toUInt64 = true := by simpa [room] using cmp_le n.toNat_lt valid.fits
  have cmp : runOp policy cap m (.cmp .le (.reg 1) (.reg 3)) = .ok ⟨true,cap,m⟩ := by rw [←fits]; rfl
  have len : runOp policy cap m (.len 4 0) = .ok ⟨true,slots v n b,m⟩ := Buffer.Holds.len_op (.inl rfl)
  rw [entry_vacant_locals c.vacant]
  exact (step (c.site 0) capacity).trans ((step (c.site 1) cmp).trans (step (c.site 2) len))

private theorem advance (c : Certificate q) (h : v.len < n.toNat) (room : n.toNat ≤ v.cap) :
    run p policy q m (fuel+5) 3 (slots v n b) = run p policy q m fuel 3 (slots (v.push b) n b) := by
  let s := slots v n b
  let temp := s.set! 5 (word b)
  let put := s.set! 0 (some (v.push b).owner)
  have lt : IR.Cmp.lt.eval v.len.toUInt64 n = true := by
    simpa [h] using cmp_lt (Nat.lt_trans h n.toNat_lt) n.toNat_lt
  have cmp : runOp policy s m (.cmp .lt (.reg 4) (.reg 1)) = .ok ⟨true,s,m⟩ := by rw [←lt]; rfl
  have place : runOp policy s m (.set 5 (.reg 2)) = .ok ⟨true,temp,m⟩ := rfl
  have store : runOp policy temp m (.put 0 5) = .ok ⟨true,put,m⟩ := Buffer.put (.inl rfl) rfl (by omega)
  have len : runOp policy put m (.len 4 0) = .ok ⟨true,slots (v.push b) n b,m⟩ := Buffer.Holds.len_op (.inl rfl)
  exact (step (c.site 3) cmp).trans ((step (c.site 4) place).trans
    ((step (c.site 5) store).trans ((jump (c.site 6)).trans (step (c.site 2) len))))

private theorem loop (c : Certificate q) (eq : v.len+k = n.toNat) (room : n.toNat ≤ v.cap) :
    Returns p policy (5*k+2) ⟨q,3,slots v n b⟩ m true (args (v.extend (List.replicate k b)) n b) m := by
  induction k generalizing v with
  | zero =>
    rw [List.replicate_zero,Buffer.extend_nil]
    let s := slots v n b
    have no : IR.Cmp.lt.eval v.len.toUInt64 n = false := by simp [show v.len = n.toNat by omega,IR.Cmp.eval]
    have cmp : runOp policy s m (.cmp .lt (.reg 4) (.reg 1)) = .ok ⟨false,s,m⟩ := by rw [←no]; rfl
    exact ⟨s,(step (c.site 3) cmp).trans (ret (c.site 7)),rfl⟩
  | succ k ih =>
    have rest := ih (v := v.push b) (by simp; omega) (by simpa)
    rw [List.replicate_succ]
    rw [Buffer.extend_push] at rest
    exact rest.before (advance c (by omega) room)

theorem Certificate.fills (c : Certificate q) (valid : v.Valid) (le : v.len ≤ n.toNat) (room : n.toNat ≤ v.cap) :
    Returns p policy (5*(n.toNat-v.len)+5) (frame q (args v n b)) m true
      (args (v.extend (List.replicate (n.toNat-v.len) b)) n b) m := by
  have rest := loop (p := p) (policy := policy) (m := m) (b := b) c (Nat.add_sub_of_le le) room
  exact rest.before (enter c valid room)

end Resize.Fill
end Vive.Core.Reference.Library.WordVector
