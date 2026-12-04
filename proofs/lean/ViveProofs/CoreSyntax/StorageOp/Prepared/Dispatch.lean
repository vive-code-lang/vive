-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Prepared.Addresses
import ViveProofs.CoreSyntax.Dispatch.Blocks
import Vive.Core.Check.Declared.HomeCalls

/-! Indexed dispatch emits its tests, calls and terminal
    returns at addresses with private dispatcher names. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Vive.Core
open Check.Dispatch (expand install)
open CoreSyntax.Dispatch (Indexed rows returns expanded_iff skipped)

private theorem block (run : expand s p i line = .ok out) (mem : b ∈ out) : Authored.Private b.label := by
  by_cases h : Indexed line.words
  · obtain ⟨d,c,_,_,layout⟩ := (expanded_iff h).mp run
    have m : b ∈ rows d i line c := by simpa [←layout] using mem
    rcases List.mem_append.mp m with arms | final
    · obtain ⟨⟨_,_⟩,_,row⟩ := List.mem_flatMap.mp arms
      simp only [List.mem_cons,List.not_mem_nil,or_false] at row
      rcases row with rfl|rfl <;> reserved_word "dispatch"
    · simp only [returns] at final
      cases eq : d.transfer <;> simp [eq,Vive.Source.Dispatch.Transfer.isTail] at final
      rcases final with rfl|rfl <;> reserved_word "dispatch"
  · rw [skipped h] at run
    cases run; simp at mem

private theorem installed (h : Context d) (run : expand s p pc line = .ok out) : Context (install d pc line out) := by
  unfold install
  split
  · exact h
  · apply h.relabel (Addresses.append h.labels ?_)
    intro addr mem token
    obtain ⟨i,fit,rfl⟩ := List.mem_mapIdx.mp mem
    exact ((block run (Array.mem_toList.mp (List.getElem_mem fit))).unwritten token).elim

theorem dispatched (h : Context d) (hit : Check.dispatch scope_ d = .ok q) : Context q := by
  unfold Check.dispatch at hit
  simp only [Std.Range.forIn'_eq_forIn'_range',bind_pure] at hit
  apply Check.Homes.visit hit Context h
  intro pc _ state _ old step
  obtain ⟨_,blocks,step⟩ := Result.bind_ok step
  cases Except.ok.inj step
  exact ⟨_,rfl,installed old (Check.atSource_ok blocks)⟩

end ViveProofs.CoreSyntax.StorageOp.Prepared
