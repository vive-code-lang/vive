-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Lists
import Vive.Core.ExclusiveSlices
import ViveProofs.CoreSyntax.Policy.Children.Projection
import ViveProofs.CoreSyntax.Types.Expression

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

private theorem generated {test : Bool}
    (h : (if test then Check.atSource loc (ValueInputs.addGenerated d names) else pure d) = .ok r) :
    r.args = d.args := by
  split at h
  · have run := Result.of_mapError h
    obtain ⟨⟨_,_⟩,_,run⟩ := Result.bind_ok run
    cases Except.ok.inj run
    rfl
  · cases Except.ok.inj h; rfl

private theorem size {f g : Child → Slot} (spans : List Child) :
    (first :: spans.flatMap fun c => [f c,g c]).length = 1 + 2*spans.length := by
  induction spans with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *; omega

private theorem branch {test : Prop} [Decidable test] {a b : Result α}
    (ok : (if test then a else b) = .ok v) : test ∧ a = .ok v ∨ ¬test ∧ b = .ok v := by
  split at ok <;> simp_all

private theorem width (h : Types.Each rel xs ys) : ys.length = xs.length := by
  induction h <;> simp_all

def Windowed (src dst : Proc) := children src ≠ [] → dst.childWindows.length = (children src).length

theorem layout (done : lowerProc records scope ids edits n pairs bound d = .ok group) :
    Frame d group.worker ∧ Windowed d group.worker := by
  unfold lowerProc at done
  rcases branch done with ⟨_,done⟩ | ⟨_,done⟩ <;> try contradiction
  obtain ⟨_,_,done⟩ := Result.bind_ok done
  obtain ⟨_,_,done⟩ := Result.bind_ok done
  rcases branch done with ⟨none_,done⟩ | ⟨_,done⟩
  · obtain ⟨_,_,done⟩ := Result.bind_ok done
    cases Except.ok.inj done
    have no := List.isEmpty_iff.mp none_
    exact ⟨.inl ⟨by simp [no],rfl⟩,fun bad => (bad no).elim⟩
  rcases branch done with ⟨_,done⟩ | ⟨native,done⟩ <;> try contradiction
  have body : d.nativeLeaf = none := by simpa using native
  obtain ⟨_,_,done⟩ := Result.bind_ok done
  split at done <;> try contradiction
  obtain ⟨spans,mode,done⟩ := Result.bind_ok done
  let count := (children d).length
  have m : (count = 1 ∨ count = 2) ∧ spans.length = count := by
    dsimp only [count]
    split at mode
    · rename_i x eq
      cases Except.ok.inj mode
      simp [eq]
    · rename_i a b eq
      split at mode <;> try contradiction
      cases Except.ok.inj mode
      simp [eq]
    · contradiction
  obtain ⟨_,_,done⟩ := Result.bind_ok done
  split at done <;> try contradiction
  obtain ⟨_,_,done⟩ := Result.bind_ok done
  obtain ⟨worker,wrap,done⟩ := Result.bind_ok done
  have args := generated wrap
  dsimp only at args
  have valid : Frame d worker := by
    refine .inr ⟨m.1,body,_,?_,args⟩
    rw [size,m.2]
  obtain ⟨ws,read,done⟩ := Result.bind_ok done
  have window := (width ((Types.each_iff _).mp read)).trans m.2
  rcases branch done with ⟨_,done⟩ | ⟨_,done⟩
  · cases Except.ok.inj done; exact ⟨valid,fun _ => window⟩
  obtain ⟨_,_,done⟩ := Result.bind_ok done
  rcases branch done with ⟨_,done⟩ | ⟨_,done⟩ <;> cases Except.ok.inj done <;> exact ⟨valid,fun _ => window⟩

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
