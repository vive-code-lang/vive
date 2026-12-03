-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Body

/-! A single-element growth starts at four or doubles the current
    capacity. The selected worker refuses a doubling outside the word range. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Capacity

def growth (cap : Nat) := if cap = 0 then 4 else cap+cap
def fits (n : Nat) := decide (growth n < 2^64)

theorem larger (n : Nat) : n < growth n := by unfold growth; split <;> omega

namespace Growth
open Machine

private def code : List Instr :=
  [.step (.cmp .eq (.reg 0) (.lit 0)) 1 3,.step (.set 1 (.lit 4)) 2 2,.ret true,
   .step (.bin .add 2 (.reg 0) (.reg 0)) 4 4,.step (.cmp .le (.reg 0) (.reg 2)) 5 7,
   .step (.set 1 (.reg 2)) 6 6,.ret true,.ret false]

abbrev Certificate (q : CheckedProc) := Body q code 1
def certify? [DecidableEq Instr] (proc : CheckedProc) := body? proc code 1
def args (n : Nat) := #[word n.toUInt64,none]
def output (n : Nat) := #[word n.toUInt64,if fits n then word (growth n).toUInt64 else none]

private def slots (n : Nat) := #[word n.toUInt64,none,none]
private def doubled (n : Nat) := #[word n.toUInt64,none,word (growth n).toUInt64]
private theorem empty (c : Certificate q) :
    Returns p policy 3 ⟨q,0,slots 0⟩ m true (output 0) m := by
  let out := #[word 0,word 4,none]
  refine ⟨out,?_,rfl⟩
  calc
    _ = run p policy q m 2 1 (slots 0) := step (ok := true) (c.site 0) rfl
    _ = run p policy q m 1 2 out := step (ok := true) (c.site 1) rfl
    _ = _ := ret (c.site 2)

private theorem check (c : Certificate q) (fit : n < 2^64) (nz : n ≠ 0) :
    run p policy q m (fuel+3) 0 (slots n) = run p policy q m fuel (if fits n then 5 else 7) (doubled n) := by
  have nonempty : IR.Cmp.eq.eval n.toUInt64 0 = false := by
    simp [IR.Cmp.eval,← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' fit,nz]
  have no : runOp policy (slots n) m (.cmp .eq (.reg 0) (.lit 0)) = .ok ⟨false,slots n,m⟩ := by rw [←nonempty]; rfl
  have double : runOp policy (slots n) m (.bin .add 2 (.reg 0) (.reg 0)) = .ok ⟨true,doubled n,m⟩ := by
    rw [doubled,growth,if_neg nz,show (n+n).toUInt64 = n.toUInt64+n.toUInt64 by simp]; rfl
  have carry : IR.Cmp.le.eval n.toUInt64 (growth n).toUInt64 = fits n := by
    unfold fits growth; rw [if_neg nz]; exact addition_fits fit fit
  have cmp : runOp policy (doubled n) m (.cmp .le (.reg 0) (.reg 2)) = .ok ⟨fits n,doubled n,m⟩ := by
    rw [←carry]; rfl
  exact (step (c.site 0) no).trans ((step (c.site 3) double).trans (step (c.site 4) cmp))

theorem Certificate.chooses (c : Certificate q) (fit : n < 2^64) :
    Returns p policy 5 (frame q (args n)) m (fits n) (output n) m := by
  rw [frame,entry_vacant_locals c.vacant]
  by_cases nz : n = 0
  · subst n; exact (empty c).extend (by decide)
  have prov := check (p := p) (policy := policy) (m := m) (fuel := 2) c fit nz
  cases h : fits n
  · let out := doubled n
    have rest : Returns p policy 2 ⟨q,7,out⟩ m false (output n) m :=
      ⟨out,ret (c.site 7),by rw [output,h]; rfl⟩
    rw [h] at prov
    exact rest.before prov
  · let out := #[word n.toUInt64,word (growth n).toUInt64,word (growth n).toUInt64]
    have write : runOp policy (doubled n) m (.set 1 (.reg 2)) = .ok ⟨true,out,m⟩ := rfl
    have rest : Returns p policy 2 ⟨q,5,doubled n⟩ m true (output n) m :=
      ⟨out,(step (c.site 5) write).trans (ret (c.site 6)),by rw [output,h]; rfl⟩
    rw [h] at prov
    exact rest.before prov
end Growth
end Capacity

end Vive.Core.Reference.Library.WordVector
