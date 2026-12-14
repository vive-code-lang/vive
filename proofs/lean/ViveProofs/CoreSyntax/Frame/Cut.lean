-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Entry

/-! Call/fork cuts retain every storage position of a named
    frame, regardless of the selected live subset. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame cutPart cutTokens)
open Layouts (Segments)
open Header (bind_iff)

def CutPart (frames : List Frame) (w : String) (ts : List String) :=
  (∃ u, Chosen frames w u ∧ ts = names u.frame) ∨ (¬marked '%' w ∧ ts = [w])

def Rendered (fs : List Frame) (render : Frame → String → String) (w : String) (xs : List String) :=
  (∃ u, Chosen fs w u ∧ xs = (names u.frame).map (render u.frame)) ∨ (¬marked '%' w ∧ xs = [w])

theorem cut_render (schemas : Collection ms fs) :
    cutPart fs w render = .ok ts ↔ Rendered fs (fun f => (render f).get) w ts := by
  by_cases m : marked '%' w
  · have yes : w.startsWith "%" := marked_iff.mpr m
    simp [cutPart,Text.isPrefixOf_eq,yes,bind_iff,resolve_iff schemas yes,Rendered,m,pure,Except.pure]
    simp [names,eq_comm,Function.comp_def]
  · have no : ¬ w.startsWith "%" := fun h => m (marked_iff.mp h)
    have off (u) : ¬Chosen fs w u := fun sel => m sel.marker
    simp [cutPart,Text.isPrefixOf_eq,no,Rendered,off,m,pure,Except.pure,bind,Except.bind,eq_comm]

theorem cut_part (schemas : Collection ms fs) : cutPart fs w = .ok ts ↔ CutPart fs w ts := by
  simp only [cut_render schemas,Rendered,List.map_id,CutPart]

theorem cut_iff (schemas : Collection ms fs) : cutTokens fs ws = .ok ts ↔ Segments (CutPart fs) ws ts :=
  Segments.flatMapM_iff (fun _ _ => cut_part schemas)

theorem takes_all (schemas : Collection ms fs) (sel : Chosen fs w u) :
    cutTokens fs [w] = .ok (names u.frame) :=
  (cut_iff schemas).mpr ⟨_,.cons (.inl ⟨u,sel,rfl⟩) .nil,by simp⟩

end ViveProofs.CoreSyntax.Schemas

