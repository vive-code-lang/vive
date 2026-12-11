-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.GroupOrigin
import ViveProofs.CoreSyntax.Policy.Children.Projection

/-! The child's declared formal can only be implemented by a
    checked body. The generated worker has exactly the declared
    ordinary formal suffix after its backing owner and bounds. -/
namespace ViveProofs.CoreSyntax.Policy.Children
open Vive.Core ExclusiveSlices

def Frame (src dst : Proc) :=
  let count := (children src).length
  (count = 0 ∧ dst.args = src.args) ∨
    ((count = 1 ∨ count = 2) ∧ src.nativeLeaf = none ∧
      ∃ pre : List Slot, pre.length = 1+2*count ∧ dst.args = pre ++ src.args.drop count)

private theorem size {f g : Child → Slot} (spans : List Child) :
    (first :: spans.flatMap fun c => [f c,g c]).length = 1 + 2*spans.length := by
  induction spans with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *; omega

def Windowed (src dst : Proc) := children src ≠ [] → dst.childWindows.length = (children src).length

theorem layout (done : lowerProc records scope ids edits n pairs bound d = .ok group) :
    Frame d group.worker ∧ Windowed d group.worker := by
  cases group_origin done with
  | ordinary plain _ =>
    have no := List.isEmpty_iff.mp plain
    exact ⟨.inl ⟨by simp [no],rfl⟩,fun h => (h no).elim⟩
  | child f layout _ inputs =>
    rw [inputs.shape]
    refine ⟨.inr ⟨layout.count,layout.leaf,f.head n,?_,rfl⟩,fun _ => layout.windows⟩
    rw [ChildFrame.head,size,layout.spans]

theorem frame (done : lowerProc records scope ids edits n pairs bound d = .ok group) : Frame d group.worker :=
  (layout done).1

theorem Windowed.present (h : Windowed d dst) (live : children d ≠ []) : dst.childWindows ≠ [] := by
  intro bad
  have n := h live
  rw [bad] at n
  exact live (List.eq_nil_of_length_eq_zero n.symm)

theorem Frame.excludes (h : Frame d dst) (nonempty : children d ≠ []) : d.nativeLeaf = none := by
  rcases h with ⟨empty,_⟩|⟨_,body,_⟩
  · exact (nonempty (List.eq_nil_of_length_eq_zero empty)).elim
  · exact body

theorem Frame.ordinal (h : Frame d dst) (n : (children d).length = c) (nz : 0 < c) (ord : c ≤ i) :
    dst.args[i+c+1]? = d.args[i]? := by
  unfold Frame at h
  rw [n] at h
  rcases h with ⟨zero,_⟩|⟨_,_,pre,length,eq⟩
  · omega
  rw [eq,List.getElem?_append_right (by omega),List.getElem?_drop]
  congr 1; omega

end ViveProofs.CoreSyntax.Policy.Children
