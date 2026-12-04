-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Assembly.Header

/-! The assembly fallback materializes the incoming occupancy bitmap. Its value at each position equals the liveness of that formal. -/
namespace ViveProofs.Execution.Assembly
open Vive.Core Vive.Core.Typing
open ViveProofs.Typing.Producer

private def add (mask : Nat) (v : Slot × Nat) := if v.1.live then mask ||| (1 <<< v.2) else mask

private theorem placed : (1 <<< n).testBit i = decide (n = i) := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]

private theorem bits (xs : List (Slot × Nat)) (start i : Nat) :
    (xs.foldl add start).testBit i ↔ start.testBit i ∨ ∃ x ∈ xs, x.1.live ∧ x.2 = i := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    cases h : x.1.live <;>
      simp only [add,h,Bool.false_eq_true,↓reduceIte,Nat.testBit_or,placed,Bool.or_eq_true,decide_eq_true_eq,
        or_assoc] <;> simp [or_and_right,exists_or,h]

private def mask (d : Proc) := d.args.zipIdx.foldl add 0

private theorem matches_ {d : Proc} (read : d.args[i]? = some s) : (mask d).testBit i = s.live := by
  apply Bool.eq_iff_iff.mpr
  rw [mask,bits]
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_or]
  constructor
  · rintro ⟨⟨t,j⟩,hit,live,rfl⟩
    have orig : d.args[j]? = some t := by simpa using List.mk_mem_zipIdx_iff_getElem?.mp hit
    cases Option.some.inj (orig.symm.trans read)
    exact live
  intro live
  exact ⟨(s,i),List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using read),live,rfl⟩

private theorem emitted {q : CheckedProc} (asm : q.decl.isAssembly) :
    q.declineAssembly.occupancy = #[.narrow (mask q.declineAssembly.decl)] ∧ q.declineAssembly.unwindAt 0 = [] := by
  obtain ⟨_,leaf⟩ := native asm
  simp only [CheckedProc.declineAssembly,leaf,CheckedProc.ofCode,CheckedProc.ofFrame]
  exact ⟨rfl,rfl⟩

theorem mask_live {q : CheckedProc} (asm : q.decl.isAssembly) :
    q.declineAssembly.occupancy[0]?.isSome ∧ q.declineAssembly.unwindAt 0 = [] ∧
      ∀ (i : Nat) s, q.declineAssembly.decl.args[i]? = some s → q.declineAssembly.occupiedAt 0 i = s.live := by
  obtain ⟨set_,unwind⟩ := emitted asm
  refine ⟨by simp [set_],unwind,?_⟩
  intro i s hit
  simp [CheckedProc.occupiedAt,set_,matches_ hit]

end ViveProofs.Execution.Assembly
