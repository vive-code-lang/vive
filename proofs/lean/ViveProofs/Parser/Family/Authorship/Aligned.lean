-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Composed.Block
import ViveProofs.Parser.Family.Assembly.Aligned

/-! Nested static bodies are read after removing a parent margin.
    A marked assembly row still has enough whitespace in the
    original text for removal of the combined margin. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (RowOrigin ExpandedRow DeclarationFamily DeclarationFamilies FamilyBody)
namespace Authorship
open Assembly (Aligned Pipe spaces)
open Composed (relocate relative Child)
open Vive.Surface.Frame.FamilyBody (visible)

def Padded (body : FamilyBody) := ∀ j, (live : j < body.rows.size) → Aligned body.rows[j] body.indent

private theorem spaces_drop {xs : List Char} (n : Nat) (fit : n ≤ (xs.takeWhile Char.isWhitespace).length) :
    (xs.drop n).dropWhile Char.isWhitespace = xs.dropWhile Char.isWhitespace ∧
      n + ((xs.drop n).takeWhile Char.isWhitespace).length = (xs.takeWhile Char.isWhitespace).length := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp at fit
    | cons c cs =>
      by_cases ok : c.isWhitespace <;> simp [ok] at fit
      obtain ⟨left,right⟩ := ih fit
      simp [ok,left]
      omega

private theorem relative_pipe (pipe : Pipe row) (pad : Aligned row n) :
    Pipe (row.drop n) ∧ n + (spaces (row.drop n)).length = (spaces row).length := by
  obtain ⟨eq,sz⟩ := spaces_drop n (pad pipe)
  unfold Pipe spaces
  have drop : (row.drop n).toList = row.toList.drop n := Text.drop_eq ..
  rw [drop,eq]
  exact ⟨pipe,sz⟩

theorem padded (h : Child body first f sub) (parent : Padded body) : Padded sub.body := by
  obtain ⟨part,region,rfl⟩ := h
  have := region.1
  subst first
  intro j bound pipe
  have there : j < part.rows.size := by
    have hi := region.bounds.2.2
    rw [region.size]
    simp [relocate] at bound
    omega
  obtain ⟨pos,_,_,aligned⟩ := region.member there
  have in_ : part.first+j < body.rows.size := by simpa [relative] using pos
  let original := body.rows[part.first+j]
  let n := body.indent + part.indent
  have row : (relocate body ⟨f,part⟩).body.rows[j] = visible n original := by simp [relocate,n,original]
  rw [row] at pipe ⊢
  have eq := Assembly.visible_pipe pipe
  rw [eq] at pipe ⊢
  obtain ⟨rel,len⟩ := relative_pipe pipe (parent _ in_)
  have fit : part.indent ≤ (spaces (original.drop body.indent)).length := by
    simp only [relative,Array.getElem_map,Body.padding_eq] at aligned
    exact aligned rel.content
  change body.indent + part.indent ≤ (spaces original).length
  omega

end Authorship

end ViveProofs.Parser.Family
