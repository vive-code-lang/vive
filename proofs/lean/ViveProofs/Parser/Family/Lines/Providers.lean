-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Text
import ViveProofs.Parser.Family.Scope.Local

/-! The inventory contains only source rows from local or imported
    family declarations. The comment view replaces hidden characters
    by spaces and preserves the file's line breaks. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily TemplateScope)
namespace Lines
open Vive.Source.Comments (blank blanks)
open Vive.Surface.Frame.FamilyBody (visible)

theorem resolved (h : CoreSyntax.Comments.Input src lines) : Written lines.toList := by
  obtain ⟨_,_,_,_,fields⟩ := h
  exact fields.clean

private theorem blanked (h : Single row) : Single (blanks row) := by
  unfold Single
  rw [CoreSyntax.Comments.blanks_eq]
  intro m
  obtain ⟨c,hit,val⟩ := List.mem_map.mp m
  have ne : c ≠ '\n' := fun eq => h (eq ▸ hit)
  simp [blank,ne] at val

theorem kept (h : Single row) : Single (visible indent row) := by
  unfold visible
  split
  · exact h
  · dsimp only
    split
    · exact blanked h
    · exact h

theorem body (input : Written lines.toList) (h : Body lines first region asm) : Written region.rows.toList := by
  intro r mem
  obtain ⟨j,live,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
  obtain ⟨inside,eq,_⟩ := Body.member h live
  rw [eq]
  exact kept (input _ (Array.mem_toList_iff.mpr (Array.getElem_mem inside)))

theorem definition (found : Collection.Origin path src key d) : Written d.body.toList := by
  obtain ⟨_,_,words,span,eq,_⟩ := found.body
  rw [←eq]
  exact body (resolved words) span

def Providers (fs : TemplateScope) := ∀ (name : String) (d : DeclarationFamily), Declared.Present fs name d → Written d.body.toList

theorem empty : Providers {} := by intro n d h; simp [Declared.Present,TemplateScope.defined?] at h

theorem layers (h : Scope.Layers file src deps fs) (imports : Providers deps) : Providers fs := by
  intro n d found
  rcases found with direct_ | inherited
  · rcases h.lookup.mp direct_ with own | ⟨_,dep⟩
    · exact definition own
    · exact imports _ _ (.inl dep)
  · cases h <;> exact imports _ _ (.inr inherited)

end Lines

end ViveProofs.Parser.Family
