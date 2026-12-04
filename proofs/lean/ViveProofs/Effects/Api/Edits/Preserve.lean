-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Document
import ViveProofs.Effects.Api.Selection

/-! Changes outside a selected contract can affect its checked
    bodies, their callers, analysis results and public-name table.
    If the same named headers are selected under a common type
    context, both the canonical payload and the resulting API
    including its fingerprint are identical. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface
open Driver (Interface)

structure Preserved (i j : Interface) (req : Option String) : Prop where
  payload : i.contract req = j.contract req
  report : i.api req = j.api req

theorem preserve (context : Context i j request.isNone) (first : i.selectApi request = .ok (fs,ss))
    (second : j.selectApi request = .ok (gs,ts)) (rows : Procedures i j fs gs) (schemes : Schemes ss ts) :
    Preserved i j request := by
  have eq : i.contract request = j.contract request := by
    unfold Interface.contract
    rw [first,second]
    exact document context rows schemes
  exact ⟨eq,by unfold Interface.api; rw [eq]⟩

theorem choice (found : Selected i (some n) n f) : i.selectApi (some n) = .ok (#[(n,f)],#[]) := by
  have absent := found.2.1
  have looked := found.2.2
  unfold Interface.selectApi
  dsimp only
  split <;> rename_i h
  · simp only [scheme?,h,if_pos] at absent
    rw [absent]
    simp [looked]; rfl
  · simp [looked]; rfl

theorem named (context : Context i j false) (left : Selected i (some n) n f) (right : Selected j (some n) n g)
    (form : Header i.checked.types j.checked.types f g) : Preserved i j (some n) :=
  preserve context (choice left) (choice right) (.one ⟨rfl,form⟩) ⟨rfl,by simp [ViveProofs.Surface.Rewrite.Each]⟩

end ViveProofs.Effects.Api.Edits
