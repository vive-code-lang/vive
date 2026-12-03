-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Cursor.Buffer
import Vive.Core.Reference.Library.Body

/-! Each iteration fills one reserved slot and increments the live
    length. The distance to the requested target decreases by one. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Resize.Fill
open Machine

structure Loop (q : CheckedProc) : Prop where
  copy : q.code[4]? = some (.step (.set 5 (.reg 2)) 5 5)
  put : q.code[5]? = some (.step (.put 0 5) 6 11)
  inc : q.code[6]? = some (.step (.bin .add 3 (.reg 3) (.lit 1)) 7 7)
  cmp : q.code[7]? = some (.step (.cmp .lt (.reg 3) (.reg 1)) 4 10)
  exit : q.code[10]? = some (.ret true)

def loop? [DecidableEq Instr] (q : CheckedProc) : Option (PLift (Loop q)) :=
  if h : q.code[4]? = some (.step (.set 5 (.reg 2)) 5 5) ∧
      q.code[5]? = some (.step (.put 0 5) 6 11) ∧
      q.code[6]? = some (.step (.bin .add 3 (.reg 3) (.lit 1)) 7 7) ∧
      q.code[7]? = some (.step (.cmp .lt (.reg 3) (.reg 1)) 4 10) ∧ q.code[10]? = some (.ret true)
  then some ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩⟩ else none

def out (v : Buffer) (n b : UInt64) := #[some v.owner,word n,word b]
def slots (v : Buffer) (n b d : UInt64) := #[some v.owner,word n,word b,word v.len.toUInt64,word d,none]
variable {v : Buffer} {n : UInt64}

def pc (v : Buffer) (n : UInt64) := if v.len < n.toNat then 4 else 10

private theorem advance (c : Loop q) (h : v.len < n.toNat) (room : n.toNat ≤ v.cap) :
    run p policy q m (fuel+4) 4 (slots v n b d) = run p policy q m fuel (pc (v.push b) n) (slots (v.push b) n b d) := by
  let s := slots v n b d
  let temp := s.set! 5 (word b)
  let put := s.set! 0 (some (v.push b).owner)
  let u := slots (v.push b) n b d
  have place : runOp policy s m (.set 5 (.reg 2)) = .ok ⟨true,temp,m⟩ := rfl
  have store : runOp policy temp m (.put 0 5) = .ok ⟨true,put,m⟩ := Buffer.put (.inl rfl) rfl (by omega)
  have idx : runOp policy put m (.bin .add 3 (.reg 3) (.lit 1)) = .ok ⟨true,u,m⟩ := by
    simp only [u,slots,Buffer.push_len,show (v.len+1).toUInt64=v.len.toUInt64+1 by simp]; rfl
  have small : (v.push b).len < 2^64 := by have := n.toNat_lt; simp; omega
  have lt : IR.Cmp.lt.eval (v.push b).len.toUInt64 n = decide ((v.push b).len < n.toNat) := by
    simpa using cmp_lt small n.toNat_lt
  have cmp : runOp policy u m (.cmp .lt (.reg 3) (.reg 1)) = .ok ⟨decide ((v.push b).len < n.toNat),u,m⟩ := by
    rw [←lt]; rfl
  have last : run p policy q m (fuel+1) 7 u = run p policy q m fuel (pc (v.push b) n) u := by
    rw [step c.cmp cmp]; simp only [decide_eq_true_eq,pc]
  exact (step c.copy place).trans ((step c.put store).trans ((step c.inc idx).trans last))

private theorem loop (c : Loop q) (eq : v.len+k = n.toNat) (room : n.toNat ≤ v.cap) :
    Returns p policy (4*k+1) ⟨q,pc v n,slots v n b d⟩ m true (out (v.extend (List.replicate k b)) n b) m := by
  induction k generalizing v with
  | zero =>
    rw [pc,if_neg (show ¬v.len < n.toNat by omega),List.replicate_zero,Buffer.extend_nil]
    exact ⟨slots v n b d,ret c.exit,rfl⟩
  | succ k ih =>
    have lt : v.len < n.toNat := by omega
    have rest := ih (v := v.push b) (by simp; omega) (by simpa)
    rw [pc,if_pos lt,List.replicate_succ]
    rw [Buffer.extend_push] at rest
    exact rest.before (advance c lt room)

theorem Loop.fills (c : Loop q) (lt : v.len < n.toNat) (room : n.toNat ≤ v.cap) :
    Returns p policy (4*(n.toNat-v.len)+1) ⟨q,4,slots v n b d⟩ m true
      (out (v.extend (List.replicate (n.toNat-v.len) b)) n b) m := by
  have proof := loop (p := p) (policy := policy) (m := m) (b := b) (d := d) c (Nat.add_sub_of_le (Nat.le_of_lt lt)) room
  simpa [pc,lt] using proof
end Resize.Fill

end Vive.Core.Reference.Library.WordVector
