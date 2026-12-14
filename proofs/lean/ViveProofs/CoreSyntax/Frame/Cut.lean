-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Entry

/-! A grouped call or fork operand names one complete layout. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame storageKey cutPart cutTokens)
open Layouts (Segments)
open Header (bind_iff)

def Rendered (fs : List Frame) (render : Frame → String → String) (w : String) (xs : List String) :=
  (∃ f : Frame, Chosen fs w ⟨f,none⟩ ∧ xs = (names f).map (render f)) ∨ (¬marked '%' w ∧ xs = [w])

abbrev CutPart (frames : List Frame) := Rendered frames fun _ => id

theorem complete : Chosen fs w ⟨f,none⟩ ↔ Ref w f.key none ∧ Clear f.key ∧ f ∈ fs := by
  constructor
  · rintro ⟨state,⟨ref,clear⟩,mem,sel⟩
    cases sel
    exact ⟨ref,clear,mem⟩
  · rintro ⟨ref,clear,mem⟩
    exact ⟨none,⟨ref,clear⟩,mem,.full⟩

theorem cut_render (schemas : Collection ms fs) :
    cutPart fs w render = .ok ts ↔ Rendered fs (fun f => (render f).get) w ts := by
  by_cases m : marked '%' w
  · have yes : w.startsWith "%" := marked_iff.mpr m
    simp [cutPart,Text.isPrefixOf_eq,yes,bind_iff,resolve_iff schemas yes,Rendered,m,pure,Except.pure]
    constructor
    · rintro ⟨⟨f,_|_⟩,sel,ok⟩
      · refine ⟨f,sel,?_⟩
        simpa [bind,Except.bind,names,Function.comp_def,eq_comm] using ok
      · cases ok
    · rintro ⟨f,sel,rfl⟩
      exact ⟨⟨f,none⟩,sel,by simp [bind,Except.bind,names,Function.comp_def]⟩
  · have no : ¬ w.startsWith "%" := fun h => m (marked_iff.mp h)
    have off (u) : ¬ Chosen fs w u := fun sel => m sel.marker
    simp [cutPart,Text.isPrefixOf_eq,no,Rendered,off,m,pure,Except.pure,bind,Except.bind,eq_comm]

theorem cut_part (schemas : Collection ms fs) : cutPart fs w = .ok ts ↔ CutPart fs w ts :=
  cut_render schemas

theorem cut_iff (schemas : Collection ms fs) : cutTokens fs ws = .ok ts ↔ Segments (CutPart fs) ws ts :=
  Segments.flatMapM_iff (fun _ _ => cut_part schemas)

theorem takes_all (schemas : Collection ms fs) (mem : f ∈ fs) (clear : Clear f.key) (ref : Ref w f.key none) :
    cutTokens fs [w] = .ok (names f) :=
  (cut_iff schemas).mpr ⟨_,.cons (.inl ⟨f,complete.mpr ⟨ref,clear,mem⟩,rfl⟩) .nil,by simp⟩

theorem forwards_all (schemas : Collection ms fs) (sel : Chosen fs w u) :
    cutTokens fs [storageKey w] = .ok (names u.frame) := by
  obtain ⟨state,⟨ref,clear⟩,mem,_⟩ := sel
  apply takes_all schemas mem clear
  have whole : ∀ c ∈ u.frame.key.toList, c != '.' :=
    fun _ h => bne_iff_ne.mpr (fun eq => clear (eq ▸ h))
  unfold Ref at *
  rw [storageKey,Text.takeWhile,ref]
  change ('%' :: (u.frame.key.toList ++ suffix state)).takeWhile (· != '.') = '%' :: u.frame.key.toList ++ suffix none
  rw [List.takeWhile_cons, List.takeWhile_append_of_pos whole]
  cases state <;> simp [suffix]

end ViveProofs.CoreSyntax.Schemas
