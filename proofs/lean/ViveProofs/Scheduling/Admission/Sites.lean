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
    Parallel.Site.forbidden s (mapped ds q i ins,i) = Parallel.Site.forbidden s (ins,i) := by
  unfold mapped; split
  · unfold suppress; split <;> rfl
  · rfl

private theorem outside_iff : Parallel.outside q s ↔
    ∃ ins i, q.code[i]? = some ins ∧ s.forbidden (ins,i) := by
  unfold Parallel.outside
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨ins,i⟩,h,ok⟩
    exact ⟨ins,i,by simpa using List.mk_mem_zipIdx_iff_getElem?.mp h,ok⟩
  · rintro ⟨ins,i,h,ok⟩
    exact ⟨(ins,i),List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using h),ok⟩

private theorem outside (ds : Mask) (q : CheckedProc) (s : Parallel.Site) :
    Parallel.outside (ds.proc q) s = Parallel.outside q s := by
  apply Bool.eq_iff_iff.mpr
  rw [outside_iff,outside_iff]
  constructor
  · rintro ⟨_,i,h,ok⟩
    rw [cell] at h
    obtain ⟨ins,hit,rfl⟩ := Option.map_eq_some.mp h
    exact ⟨ins,i,hit,(mapped_edge ds q i ins) ▸ ok⟩
  · rintro ⟨ins,i,h,ok⟩
    exact ⟨mapped ds q i ins,i,by rw [cell,h];rfl,by rw [mapped_edge]; exact ok⟩

/-- Suppression preserves all edges and all calls. Unmodified
    launch instructions have the same checked parallel site. -/
theorem site_eq (ds : Mask) (q : CheckedProc) (pc : Nat) (ok : ds.rejects q pc = false) :
    Parallel.site (ds.proc q) pc = Parallel.site q pc := by
  simp only [Parallel.site,code,ok,Bool.false_eq_true,↓reduceIte,call,outside,declaration]

end Mask

end ViveProofs.Scheduling.Admission
