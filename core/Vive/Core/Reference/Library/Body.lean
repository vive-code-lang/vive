-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Execution

namespace Vive.Core.Reference.Library

/-- Match a loop with a known invariant against the instructions that
    the selected procedure actually executes. -/
structure Body (q : CheckedProc) (code : List Instr) (locals : Nat) : Prop where
  same : q.code.toList = code
  vacant : VacantLocals q locals

def body? [DecidableEq Instr] (q : CheckedProc) (code : List Instr) (locals : Nat) :
    Option (PLift (Body q code locals)) :=
  if h : q.code.toList = code ∧ VacantLocals q locals then some ⟨⟨h.1,h.2⟩⟩ else none

theorem Body.site (body : Body q code locals) (i : Nat) : q.code[i]? = code[i]? := by
  rw [← Array.getElem?_toList,body.same]

theorem cmp_lt {a b : Nat} (ha : a < UInt64.size) (hb : b < UInt64.size) :
    IR.Cmp.lt.eval a.toUInt64 b.toUInt64 = decide (a < b) := by
  simp [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' ha,UInt64.toNat_ofNat_of_lt' hb]

theorem cmp_le {a b : Nat} (ha : a < UInt64.size) (hb : b < UInt64.size) :
    IR.Cmp.le.eval a.toUInt64 b.toUInt64 = decide (a ≤ b) := by
  simp [IR.Cmp.eval,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' ha,UInt64.toNat_ofNat_of_lt' hb]

theorem addition_fits {n m : Nat} (nf : n < 2^64) (mf : m < 2^64) :
    IR.Cmp.le.eval n.toUInt64 (n+m).toUInt64 = decide (n+m < 2^64) := by
  apply Bool.eq_iff_iff.mpr
  simp only [IR.Cmp.eval,decide_eq_true_eq,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' nf,UInt64.toNat_ofNat']
  omega

theorem word_sub {a b : Nat} (le : b ≤ a) :
    a.toUInt64 - b.toUInt64 = (a-b).toUInt64 := by
  calc
    _ = ((a-b) + b).toUInt64 - b.toUInt64 := by rw [Nat.sub_add_cancel le]
    _ = _ := by simp

theorem Returns.before (h : Returns p policy fuel f m tag out final)
    (ran : Machine.exec p policy start g [] initial = Machine.exec p policy fuel f [] m) :
    Returns p policy start g initial tag out final := by
  obtain ⟨slots,done,pref⟩ := h
  exact ⟨slots,ran.trans done,pref⟩

/-- A decision spends one step and needs fuel for at most one arm. -/
theorem Returns.branch {c : Prop} [Decidable c] (site : q.code[pc]? = some (.step op y n))
    (test : runOp policy s m op = .ok ⟨decide c,t,next⟩)
    (yes : c → Returns p policy k ⟨q,y,t⟩ next tag out final)
    (no : ¬c → Returns p policy l ⟨q,n,t⟩ next tag out final) :
    Returns p policy (max k l + 1) ⟨q,pc,s⟩ m tag out final := by
  by_cases check : c
  · rw [decide_eq_true check] at test
    exact ((yes check).before (step site test)).extend (by omega)
  · rw [decide_eq_false check] at test
    exact ((no check).before (step site test)).extend (by omega)

end Vive.Core.Reference.Library
