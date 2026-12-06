-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Item
import ViveProofs.Parser.Family.Header

/-! The bare token derivation for static headers. A comma on the
    preceding line immediately before the closing bracket is a
    layout form. This projection covers the remaining endings. -/
namespace ViveProofs.Parser.Family
open Grammar (Rules Rule Supplies)
open Grammar.Rule (ref literal optional many)
local infixr:60 " ⋅ " => Rule.seq
namespace Form
open Vive.Surface (Cursor)

def prev (t : Cursor) := {t with pos:=t.pos-2}

def TightEnd (t : Cursor) := (token (prev t)).text ≠ "," ∨ Later (prev t) = false

private theorem previous : prev (advance (advance s)) = s := by
  unfold prev advance
  simp

private theorem closed (h : Separator lines s false t) (last : TightEnd t) : (token s).text = "]" ∧ advance s = t := by
  unfold Separator at h
  split at h
  · rename_i eq; exact ⟨eq,h.2⟩
  · obtain ⟨comma,rest⟩ := h
    split at rest
    · rename_i yes
      obtain ⟨_,rfl⟩ := rest
      have nl := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1).2
      simp [TightEnd,previous,comma,nl] at last
    · cases rest.1

theorem continuation (h : Separator lines s true t) : (token s).text = "," ∧ advance s = t := by
  unfold Separator at h
  split at h
  · cases h.1
  · obtain ⟨comma,rest⟩ := h
    split at rest
    · cases rest.1
    · exact ⟨comma,rest.2⟩

private theorem entries (valid : StaticSchema g) (src : Input s)
    (h : Series (Row tuple n) (Separator lines) s rs t)
    (positive : 0 < n) :
    ∃ u v, Syntax g staticItem s u ∧ Syntax g (many (literal "," ⋅ staticItem)) u v ∧ Separator lines v false t := by
  induction h with
  | last row end_ =>
    exact ⟨_,_,tableRow valid src row positive,.none,end_⟩
  | next row more _ ih =>
    obtain ⟨comma,rfl⟩ := continuation more
    obtain ⟨_,_,a,b,c⟩ := ih (src.span (row.span positive).1).advance
    exact ⟨_,_,tableRow valid src row positive,((Syntax.literal comma).seq a).more b,c⟩

theorem items (valid : StaticSchema g) (src : Input s) (h : Series (Row tuple n) (Separator lines) s rs t)
    (positive : 0 < n) :
    ∃ v, Syntax g (ref "family-lines") s v ∧ Separator lines v false t := by
  obtain ⟨_,_,a,b,end_⟩ := entries valid src h positive
  exact ⟨_,(a.seq b).grant (valid.rules _ (sequence staticItem) (by simp [staticShapes])),end_⟩

theorem table (valid : StaticSchema g) (src : Input s) (h : Literal tuple n s rows t) (tail : TightEnd t)
    (positive : 0 < n) : Syntax g (ref "family-rows") s t := by
  have parsed : Syntax g bracket s t := by
    obtain ⟨left,entries_⟩ := h
    split at entries_
    · rename_i right
      rw [←entries_.2]
      exact (Syntax.literal left).seq (Syntax.absent.seq (Syntax.literal right))
    · obtain ⟨_,payload,sep⟩ := items valid src.advance entries_ positive
      obtain ⟨right,rfl⟩ := closed sep tail
      exact (Syntax.literal left).seq (payload.present.seq (Syntax.literal right))
  exact parsed.grant (valid.rules _ _ (by simp [staticShapes]))

theorem count (valid : StaticSchema g) (src : Counted n s rows t) : Syntax g (ref "family-rows") s t := by
  obtain ⟨mark,_,n,_,high,_,rfl⟩ := src
  have num : Syntax g (.token "INT") (advance s) (advance (advance s)) :=
    .lexical ((Grammar.Lexical.integer_iff _).mpr ⟨n,high⟩)
  exact ((Syntax.literal mark).seq num).grant (valid.rules _ counted (by simp [staticShapes]))

theorem static (valid : StaticSchema g) (src : Input s) (h : Header none s f t) (tail : TightEnd t) :
    Syntax g (ref "static-header") s t := by
  have size := h.names.2
  obtain ⟨kw,for_,tuple,u,v,op,ps,mark,tb⟩ := h
  have name := binder valid.toSchema src.plain.advance.advance op ps
  have raw := ((src.advance.advance.span op.span).span ps.span.1).advance
  have rows_ : Syntax g (ref "family-rows") (advance v) t := by
    rcases tb with num | ⟨_,lit | ⟨_,bad,_⟩⟩
    · exact count valid num
    · exact table valid raw lit tail size
    · cases bad
  have rule : Syntax g staticHead s t :=
    (Syntax.literal kw).seq ((Syntax.literal for_).seq (name.seq ((Syntax.literal mark).seq rows_)))
  exact rule.grant (valid.rules _ _ (by simp [staticShapes]))

end Form

end ViveProofs.Parser.Family
