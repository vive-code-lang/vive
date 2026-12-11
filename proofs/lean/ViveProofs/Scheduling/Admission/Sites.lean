-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Graph
import Vive.Core.Parallel.Site

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

namespace Mask

private def mapped (ds : Mask) (q : CheckedProc) (i : Nat) (ins : Instr) :=
  if ds.rejects q i then suppress ins else ins

private theorem cell {ds : Mask} : (ds.proc q).code[i]? = q.code[i]?.map (mapped ds q i) := by
  rw [code]
  cases h : ds.rejects q i <;> cases q.code[i]? <;> simp [mapped,h]

private theorem call (ds : Mask) (q : CheckedProc) (i : Nat) :
    Parallel.callAt (ds.proc q) i = Parallel.callAt q i := by
  unfold Parallel.callAt
  rw [code]
  cases ds.rejects q i
  · rfl
  · cases q.code[i]? with
    | none => rfl
    | some ins =>
      cases ins with
      | step op => cases op <;> rfl
      | _ => rfl

private theorem mapped_edge (ds : Mask) (q : CheckedProc) (i : Nat) (ins : Instr) :
    Parallel.Site.forbidden s i (mapped ds q i ins) = Parallel.Site.forbidden s i ins := by
  unfold mapped; split
  · unfold suppress; split <;> rfl
  · rfl

private theorem outside (ds : Mask) (q : CheckedProc) (s : Parallel.Site) :
    Parallel.outside (ds.proc q) s = Parallel.outside q s := by
  apply Parallel.outside_congr
  intro i
  rw [cell]
  cases q.code[i]? with
  | none => rfl
  | some ins => exact mapped_edge ds q i ins

/-- Suppression preserves all edges and all calls. Unmodified
    launch instructions have the same checked parallel site. -/
theorem site_eq (ds : Mask) (q : CheckedProc) (pc : Nat) (ok : ds.rejects q pc = false) :
    Parallel.site (ds.proc q) pc = Parallel.site q pc := by
  simp only [Parallel.site,code,ok,Bool.false_eq_true,↓reduceIte,call,outside,declaration]

end Mask

end ViveProofs.Scheduling.Admission
