-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Admission
import ViveProofs.CoreSyntax.Policy.Origin.Matches

/-! Recover the exact checked review for each requested source
    limit. A source caller without parameters yields a concrete
    discharge, even if the callee is a generic application. -/
namespace ViveProofs.CoreSyntax.Policy.Origin
open Vive.Core (Proc Checked CheckedProc)

structure Witness (g : Checked) (p : Proc) (m : Marker) where
  worker : CheckedProc
  lookup : g.findProc? p.name = some worker
  preserved : Preserved p worker
  issue : Issue
  issued : Issued worker issue
  pairing : Matches p worker m issue
  review : Review g worker issue.src.pc issue.src.line issue.app m.permits

theorem Complete.witness (h : Complete source g) (review : ReviewedProgram g)
    (member : p ∈ source.procs) (here : Pending p m) : Nonempty (Witness g p m) := by
  obtain ⟨q,lookup,preserved⟩ := h p member (List.ne_nil_of_mem (markers_iff.mpr here))
  obtain ⟨b,at_,match_⟩ := preserved.forward here
  have limited : Inventory.Limited q b.src.pc b.src.line b.app m.permits := by
    rw [match_.1]
    exact at_.limited
  obtain ⟨proof⟩ := review q (Vive.Core.findDecl?_member lookup).1 _ _ _ _ limited
  exact ⟨⟨q,lookup,preserved,b,at_,match_,proof⟩⟩

theorem Witness.resources (h : Witness g p m) (mono : p.params = []) :
    Resources h.review.trace.ctx h.review.app m.permits :=
  (h.review.concrete (h.preserved.2.1.symm.trans mono)).resources

end ViveProofs.CoreSyntax.Policy.Origin
