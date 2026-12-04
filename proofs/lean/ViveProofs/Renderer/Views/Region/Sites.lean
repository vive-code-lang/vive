-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Region.Island
import ViveProofs.Renderer.Views.Group.Calls

/-!
The source history at a guarded entry is the original invocation frame. Its only internal effects are the scalar and byte reads and the selected native numerical request.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core Reference
open Native.ViewC.Region (island internal remains localOp localCall)
open Native.ViewC.Group (StagedPath)

private theorem name_of {op : Op} (bound : localCall key op) : ∃ xs, op = .call key [] xs [] := by
  unfold localCall at bound
  split at bound
  · cases beq_iff_eq.mp bound
    exact ⟨_,rfl⟩
  · contradiction

theorem local_atom {op : Op} (ok : localOp op) : ViveProofs.Renderer.Views.atom op := by
  unfold localOp at ok
  split at ok <;> first | rfl | contradiction

variable {q : CheckedProc} {pc : Nat} {initial : Slots} (h : island q key)
include h

theorem site (fetch : q.code[pc]? = some i) : internal key i := by
  have mem : i ∈ q.code.toList := List.mem_of_getElem? (i := pc) (by simpa using fetch)
  have ok := List.all_eq_true.mp h.1 i mem
  cases i with
  | ret | fault => trivial
  | jump => exact bne_iff_ne.mp ok
  | step =>
    simp only [remains,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true] at ok
    exact ⟨ok.1.1,ok.1.2,ok.2.imp_right name_of⟩

private theorem edge (fetch : q.code[pc]? = some (.step op a b)) (which : Bool) : (if which then a else b) ≠ 0 := by
  obtain ⟨left,right,_⟩ := site h fetch
  split <;> assumption

theorem fresh (path : StagedPath p policy q initial pc args) (start_ : pc = 0) : args = initial := by
  cases path with
  | entry => rfl
  | jump _ fetch => exact (site h fetch start_).elim
  | denied _ fetch _ | windowRefused _ fetch _ => exact ((site h fetch).2.1 start_).elim
  | op _ fetch _ | scheduled _ fetch _ | call _ fetch _ _ _ _ | native _ fetch _ _ _ _ =>
    exact (edge h fetch _ start_).elim

omit h in
theorem label {f : Native.ViewC.Group.Member p texts} (closed : island f.proc key)
    (fetch : f.proc.code[pc]? = some i) (live : C.Views.Control.Attached f.worker f.worker.entry pc) : pc = 0 := by
  apply closed.2 pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp fetch).1)
  exact live.marked.symm.trans (Group.startLabel f).marked

end ViveProofs.Renderer.Views.Region
