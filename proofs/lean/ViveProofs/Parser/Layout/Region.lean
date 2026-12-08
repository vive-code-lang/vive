-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Rendering

/-! The logical header forms an ordinary line or introduces ordered
    assignments, beginning on the header itself or on the following row. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface
open Vive.Surface.Frame.Logical.Layout

inductive Region (path : String) (ts : Array Token) (codes : Frame.Codes) (enabled : Bool)
    (i j : Nat) (e : Emission) : Prop where
  | ordinary (line : Printed path ts codes enabled i j e) (single : assignmentEnd ts i j = j ∧ ordinaryRow ts i j j)
  | assigned (line : Line ts i k) (stop : assignmentEnd ts i k = j) (more : ¬ordinaryRow ts i j k)
      (input : Resolved codes path enabled (ts.extract i j) group)
      (ready : Frame.Logical.AssignmentRules.indented path group = .ok e)

theorem Region.progress (s : Region path ts codes enabled i j e) (live : i+1 < ts.size) : i < j := by
  cases s with
  | ordinary line _ => exact line.extent.progress live
  | assigned line stop _ _ _ => rw [←stop]; exact Nat.lt_of_lt_of_le (line.progress live) (assignment_forward _ _ _)

private theorem chosen (diff : ¬ordinaryRow ts i j k) : renderRegion path ts codes enabled i j (k,hit) = .ok e ↔
    ∃ group, Resolved codes path enabled (ts.extract i j) group ∧
      Frame.Logical.AssignmentRules.indented path group = .ok e := by
  cases enabled <;> simp [renderRegion,diff,←resolved_iff,bind_result,pure_bind]

theorem region_iff (live : i+1 < ts.size) :
    (let line := scan ts ts[i]!.line enabled i false
     assignmentEnd ts i line.1 = j ∧ renderRegion path ts codes enabled i j line = .ok e) ↔
      Region path ts codes enabled i j e := by
  have old := print_iff (path:=path) (codes:=codes) (enabled:=enabled) (j:=j) (e:=e) live
  dsimp only at old ⊢
  cases eq : scan ts ts[i]!.line enabled i false with
  | mk k hit =>
    obtain ⟨extent,_⟩ := (scan_iff (by omega)).mp eq
    simp only [eq] at old
    by_cases same : ordinaryRow ts i j k
    · have eq : j = k := eq_of_beq (Bool.and_eq_true_iff.mp same).1
      subst k
      simp only [renderRegion,same,↓reduceIte,bind_pure]
      constructor
      · rintro ⟨s,h⟩
        exact .ordinary (old.mp ⟨rfl,h⟩) ⟨s,same⟩
      · rintro (⟨line,s⟩|⟨l,_,more,_,_⟩)
        · exact ⟨s.1,(old.mpr line).2⟩
        · exact (more (by rwa [←extent.unique l])).elim
    · rw [chosen same]
      constructor
      · rintro ⟨s,g,h,r⟩
        exact .assigned extent s same h r
      · rintro (⟨line,s⟩|⟨l,s,_,h,r⟩)
        · rw [extent.unique line.extent] at same
          exact (same s.2).elim
        · have := extent.unique l
          rw [this]
          exact ⟨s,_,h,r⟩

theorem indented_complete (h : Frame.Logical.AssignmentRules.indented path group = .ok e) :
    e.ending = .complete := by
  unfold Frame.Logical.AssignmentRules.indented at h
  dsimp only at h
  rw [bind_result] at h
  obtain ⟨⟨_,_⟩,_,hh⟩ := h
  cases hh; rfl

theorem Region.child (s : Region path ts codes enabled i j e) : e.ending.opens → Deeper ts i j := by
  cases s with
  | ordinary line _ => exact line.child
  | assigned _ _ _ _ ready => simp [indented_complete ready,Ending.opens]

end ViveProofs.Parser.Layout
