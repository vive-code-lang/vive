-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Resolution
import ViveProofs.Parser.Layout.Sites

/-! A code reference can expand to a value, a column access or a
    membership test. Each new token keeps the original site. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface

private theorem group (g : Frame.CodeGroup) (located : p site) : Sites p (g.membership site).toList := by
  intro token hit
  simp only [Frame.CodeGroup.membership,Array.toList_map,List.mem_map] at hit
  obtain ⟨_,_,rfl⟩ := hit
  exact located

private theorem supplied (located : p t.toSite)
    (piece : Codes.fragment codes path pre t family member mode = .ok xs) : Sites p xs := by
  unfold Codes.fragment at piece
  split at piece
  · contradiction
  · split at piece
    · cases piece; exact Sites.cons.mpr ⟨located,Sites.nil⟩
    split at piece
    · split at piece
      · cases piece; exact group _ located
      · contradiction
    · split at piece
      · contradiction
      · split at piece
        · split at piece
          · cases piece; exact Sites.cons.mpr ⟨located,Sites.nil⟩
          · contradiction
        · cases piece; exact Sites.cons.mpr ⟨located,Sites.nil⟩
        · cases piece
          simp only [Sites.cons, Sites.nil, and_true]
          exact ⟨located,located,located,located⟩

private theorem rewritten (h : Codes.RewriteFrom codes path subset before ts output) (pre : Sites p before)
    (src : Sites p ts) (ok : output = .ok xs) : Sites p xs := by
  induction h with
  | done => cases ok; exact pre
  | invalid => contradiction
  | plain _ _ ih =>
    obtain ⟨head,tail⟩ := Sites.cons.mp src
    exact ih (by simp [pre,head]) tail ok
  | named _ piece _ ih =>
    obtain ⟨head,tail⟩ := Sites.cons.mp src
    refine ih (Sites.append.mpr ⟨pre,supplied head piece⟩) ?_ ok
    intro t mem
    exact tail t (List.mem_of_mem_drop mem)

theorem Resolved.sites (h : Resolved codes path hit deeper kind ts line) (src : Sites p ts.toList) : Sites p line.toList := by
  cases hit
  · cases h; exact src
  · obtain ⟨xs,ok,h⟩ := h
    have typed : Sites p xs.toList := by
      unfold Frame.Logical.Layout.typeCounts at ok
      split at ok
      · cases ok
        exact src
      · rw [← CoreSyntax.Headers.Dimensions.substitute_ok ok]
        exact CoreSyntax.Headers.Dimensions.sites src _ _ _
    exact rewritten h Sites.nil typed rfl

end ViveProofs.Parser.Layout
