-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Body.Boundary

/-! A comment at the left margin is internal to a template when its
    next content row is indented. A trailing comment stays outside.
    The body ends at the first unattached margin row or EOF. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame.FamilyBody (next limit margin note content)

namespace Body

def Attached (lines : Array String) (i : Nat) :=
  ∃ j, Until lines content (i+1) j ∧ ∃ h : j < lines.size, lines[j].front.isWhitespace

def Boundary (lines : Array String) (i : Nat) (row : String) := margin row ∧ (note row → ¬Attached lines i)

abbrev Extent (lines : Array String) := Interval lines (Boundary lines)

private theorem resumes (u : Until lines content (i+1) j) :
    lines[j]?.any (·.front.isWhitespace) ↔ Attached lines i := by
  constructor
  · intro h
    by_cases live : j < lines.size
    · exact ⟨j,u,live,by simpa [live] using h⟩
    · rw [getElem?_neg lines j live] at h; cases h
  · rintro ⟨k,g,live,space⟩
    have := u.unique g
    subst k
    simpa [live] using space

private theorem complete (u : Until lines margin first last)
    (end_ : ∀ (h : last < lines.size), note lines[last] → ¬Attached lines last) : Extent lines first last := by
  refine ⟨u.order,?_,fun h => ⟨u.ending h,end_ h⟩⟩
  intro i lo hi
  obtain ⟨live,miss⟩ := u.before i lo hi
  exact ⟨live,fun hit => miss hit.1⟩

private theorem joined (u : Until lines margin first remark) (hr : remark < lines.size) (comment : note lines[remark])
    (v : Until lines content (remark+1) j) (next_ : lines[j]?.any (·.front.isWhitespace)) (rest : Extent lines (j+1) last) :
    Extent lines first last := by
  obtain ⟨k,g,live,space⟩ := (resumes v).mp next_
  have := v.unique g
  subst k
  have a := u.order
  have b := v.order
  have c := rest.order
  refine ⟨by omega,?_,rest.ending⟩
  intro i lo hi
  by_cases tail : j < i
  · exact rest.before i (by omega) hi
  by_cases head : i < remark
  · obtain ⟨inside,miss⟩ := u.before i lo head
    exact ⟨inside,fun h => miss h.1⟩
  have inside : i < lines.size := by omega
  refine ⟨inside,?_⟩
  intro ⟨left,detached⟩
  by_cases same : i = j
  · subst i
    simp [margin,space] at left
  have isNote : note lines[i] := by
    by_cases eq : i = remark
    · subst i; exact comment
    obtain ⟨_,trivia⟩ := v.before i (by omega) (by omega)
    simp [margin] at left
    simpa [content,left.2] using trivia
  exact detached isNote ⟨j,v.start (by omega) (by omega),live,space⟩

theorem limit_extent (lines : Array String) (first : Nat) : Extent lines first (limit lines first) := by
  have u := until_next lines margin first
  have v := until_next lines content (next lines margin first+1)
  rw [limit]
  split
  next hr =>
    split
    next comment =>
      dsimp only
      split
      next next_ => exact joined u hr comment v next_ (limit_extent lines _)
      next last => exact complete u (fun _ _ => mt (resumes v).mpr last)
    next plain => exact complete u (fun _ h => (plain h).elim)
  next eof => exact complete u (fun h => (eof h).elim)
termination_by lines.size - first
decreasing_by have := u.order; have := v.order; omega

theorem limit_iff : limit lines first = stop ↔ Extent lines first stop :=
  ⟨fun eq => eq ▸ limit_extent .., (limit_extent ..).unique⟩

end Body

end ViveProofs.Parser.Family
