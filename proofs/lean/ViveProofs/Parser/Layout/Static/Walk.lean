-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Step

/-! The inner walk advances through the authored token array, while
    recursion through a family copy decreases that array's size. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical.Static (walk Level)

theorem walk_iff (prior : Earlier path ts.size) (i : Nat) (levels : List Level) (acc out : Array Token) :
    walk pending codes path ts i levels acc = .ok out ↔ ∃ xs, Walk pending codes path ts i levels xs ∧ out.toList = acc.toList ++ xs := by
  have follow (live : i+1 < ts.size) {j : Nat} (go : i < j) (levels : List Level) (acc : Array Token) :=
    walk_iff (pending:=pending) (codes:=codes) prior j levels acc out
  constructor
  · intro ok
    by_cases live : i+1 < ts.size
    · by_cases at_ : At ts i
      · obtain ⟨kind,first,body,s,names,rest⟩ := (perform live at_).mp ok
        obtain ⟨start,continue_,_⟩ := s.bounds
        have skip := Nat.lt_of_lt_of_le start continue_
        cases kind with
        | condition test =>
          obtain ⟨enabled,pick,rest⟩ := (bind_result _ _).mp rest
          cases enabled
          · obtain ⟨xs,tail,eq⟩ := (follow live skip _ _).mp rest
            exact ⟨xs,.disabled s (choose_iff.mp pick) tail names,eq⟩
          · obtain ⟨xs,tail,eq⟩ := (follow live start _ _).mp rest
            exact ⟨xs,.enabled s (choose_iff.mp pick) tail names,eq⟩
        | family f =>
          obtain ⟨mid,copies,after⟩ := (bind_result _ _).mp rest
          obtain ⟨chunks,items,emitted⟩ := (copies_iff (s.ready prior) f.rows.toList.zipIdx).mp copies
          obtain ⟨ys,tail,eq⟩ := (follow live skip _ _).mp after
          exact ⟨_,.family s items tail names,by simpa [emitted] using eq⟩
      · rw [plain live at_,bind_result] at ok
        obtain ⟨_,names,next⟩ := ok
        obtain ⟨_,read,ok⟩ := (bind_result _ _).mp next
        obtain ⟨xs,tail,eq⟩ := (follow live (rowEnd_progress live) _ _).mp ok
        exact ⟨_,.plain live at_ read tail names,by simpa using eq⟩
    · have last := Nat.le_of_not_lt live
      rw [finish last] at ok
      cases Except.ok.inj ok
      exact ⟨_,.done last,by simp⟩
  · rintro ⟨xs,trace,eq⟩
    cases trace with
    | done stop =>
      rw [finish stop]
      exact congrArg Except.ok (Array.toList_inj.mp (by simpa using eq.symm))
    | plain live no read tail names =>
      rw [plain live no,bind_result]
      refine ⟨(),names,(bind_result _ _).mpr ?_⟩
      exact ⟨_,read,(follow live (rowEnd_progress live) _ _).mpr ⟨_,tail,by simpa using eq⟩⟩
    | enabled s pick tail names =>
      exact s.resume names ((bind_result _ _).mpr ⟨true,choose_iff.mpr pick,(follow s.live s.bounds.1 _ _).mpr ⟨_,tail,eq⟩⟩)
    | disabled s pick tail names =>
      have skip := Nat.lt_of_lt_of_le s.bounds.1 s.bounds.2.1
      exact s.resume names ((bind_result _ _).mpr ⟨false,choose_iff.mpr pick,(follow s.live skip _ _).mpr ⟨_,tail,eq⟩⟩)
    | @family _ _ _ _ f _ _ _ _ chunks _ s copies tail names =>
      apply s.resume names
      have skip := Nat.lt_of_lt_of_le s.bounds.1 s.bounds.2.1
      let mid := (acc.toList ++ chunks).toArray
      exact (bind_result _ _).mpr ⟨mid,(copies_iff (s.ready prior) f.rows.toList.zipIdx).mpr ⟨chunks,copies,rfl⟩,
        (follow s.live skip _ _).mpr ⟨_,tail,by simpa [mid] using eq⟩⟩
termination_by ts.size-i
decreasing_by omega

end ViveProofs.Parser.Layout.Static
