-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Reserve.Size

/-! The selected next_capacity worker implements the saturated
    doubling step without changing allocator state. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Reserve
open Adapter

namespace Next
open Machine
private def code : List Instr :=
  [.step (.cmp .eq (.reg 0) (.lit 0)) 1 3,.step (.set 0 (.lit 4)) 2 2,.ret true,
   .step (.cmp .lt (.reg 0) (.lit 9223372036854775808)) 4 9,
   .step (.cmp .le (.reg 0) (.lit 4611686018427387904)) 5 7,.step (.bin .add 0 (.reg 0) (.reg 0)) 6 6,
   .ret true,.step (.set 0 (.lit 9223372036854775808)) 8 8,.ret true,.ret false]

abbrev Certificate (q : CheckedProc) := Body q code 0
def certify? [DecidableEq Instr] (q : CheckedProc) := body? q code 0
def args (n : Nat) := #[word n.toUInt64]
def possible (n : Nat) := decide (n < top)

private theorem start (c : Certificate proc) :
    Returns p policy 5 ⟨proc,0,args 0⟩ mem true (args 4) mem := by
  refine ⟨args 4,?_,rfl⟩
  calc
    _ = run p policy proc mem 4 1 (args 0) := step (ok := true) (c.site 0) rfl
    _ = run p policy proc mem 3 2 (args 4) := step (ok := true) (c.site 1) rfl
    _ = _ := ret (c.site 2)

private theorem pre (c : Certificate proc) (fit : n ≤ top) (nz : n ≠ 0) :
    run p policy proc mem (fuel+2) 0 (args n) =
      run p policy proc mem fuel (if possible n then 4 else 9) (args n) := by
  have nonzero := (isZero (fits fit)).trans (decide_eq_false nz)
  have eq : runOp policy (args n) mem (.cmp .eq (.reg 0) (.lit 0)) = .ok ⟨false,args n,mem⟩ := by rw [←nonzero]; rfl
  have cmp : IR.Cmp.lt.eval n.toUInt64 9223372036854775808 = possible n := cmp_lt (fits fit) (fits (Nat.le_refl _))
  have le : runOp policy (args n) mem (.cmp .lt (.reg 0) (.lit 9223372036854775808)) =
      .ok ⟨possible n,args n,mem⟩ := by rw [←cmp]; rfl
  exact (step (c.site 0) eq).trans (step (c.site 3) le)

private theorem increase (c : Certificate proc) (fit : n ≤ top) (nz : n ≠ 0) :
    Returns p policy 3 ⟨proc,4,args n⟩ mem true (args (bigger n)) mem := by
  have cmp : IR.Cmp.le.eval n.toUInt64 4611686018427387904 = decide (n ≤ half) := cmp_le (fits fit) (by decide)
  have le : runOp policy (args n) mem (.cmp .le (.reg 0) (.lit 4611686018427387904)) =
      .ok ⟨decide (n ≤ half),args n,mem⟩ := by rw [←cmp]; rfl
  by_cases ok : n ≤ half
  · rw [decide_eq_true ok] at le
    rw [two nz ok]
    have double : runOp policy (args n) mem (.bin .add 0 (.reg 0) (.reg 0)) = .ok ⟨true,args (n+n),mem⟩ := by
      rw [show args (n+n) = #[word (n.toUInt64+n.toUInt64)] by simp [args]]; rfl
    exact ⟨args (n+n),(step (c.site 4) le).trans ((step (c.site 5) double).trans (ret (c.site 6))),rfl⟩
  · rw [decide_eq_false ok] at le
    rw [saturates (Nat.lt_of_not_ge ok)]
    have set : runOp policy (args n) mem (.set 0 (.lit 9223372036854775808)) = .ok ⟨true,args top,mem⟩ := rfl
    exact ⟨args top,(step (c.site 4) le).trans ((step (c.site 7) set).trans (ret (c.site 8))),rfl⟩

theorem Certificate.next (c : Certificate proc) (fit : n ≤ top) :
    Returns p policy 5 (Machine.frame proc (args n)) mem (possible n) (args (bigger n)) mem := by
  rw [Machine.frame,entry_vacant_locals c.vacant]
  by_cases nz : n = 0
  · subst n; exact start c
  have enter := pre (p := p) (policy := policy) (mem := mem) (fuel := 3) c fit nz
  cases h : possible n
  · have le : ¬ n < top := of_decide_eq_false h
    have eq : n = top := by omega
    rw [h] at enter
    have stop : Returns p policy 3 ⟨proc,9,args n⟩ mem false (args (bigger n)) mem := by
      rw [eq,at_max]
      exact ⟨args top,ret (c.site 9),rfl⟩
    exact stop.before enter
  · rw [h] at enter
    exact (increase (p := p) (policy := policy) (mem := mem) c fit nz).before enter
end Next

end Reserve

end Vive.Core.Reference.Library.WordDeque
