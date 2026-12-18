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

private theorem closed (h : Separator lines scalar s false t) (last : TightEnd t) : (token s).text = "]" ∧ advance s = t := by
  unfold Separator at h
  split at h
  · rename_i eq; exact ⟨eq,h.2⟩
  · split at h <;> try cases h.1
    obtain ⟨comma,rest⟩ := h
    split at rest
    · rename_i yes
      obtain ⟨_,rfl⟩ := rest
      have nl := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1).2
      simp [TightEnd,previous,comma,nl] at last
    · cases rest.1

theorem continuation (h : Separator lines scalar s true t) :
    ((token s).text = "," ∧ advance s = t) ∨ (scalar = true ∧ s = t) := by
  unfold Separator at h
  split at h
  · cases h.1
  · split at h
    · rename_i more
      simp at more
      exact .inr ⟨more.1.1,h.2⟩
    · obtain ⟨comma,rest⟩ := h
      split at rest
      · cases rest.1
      · exact .inl ⟨comma,rest.2⟩

private theorem appendCells (a : RowCells RowValue false flag s xs u) (b : RowCells RowValue false false u ys t)
    (first : flag = false) : RowCells RowValue false flag s (xs ++ ys) t := by
  induction a with
  | nil => cases first; exact b
  | cons mark item _ ih => exact .cons mark item (ih b rfl)

private theorem adjacent (a : Row false n s xs u) (b : Row false m u ys t) :
    Row false (n+m) s (xs++ys) t := by
  simp only [Row,ItemRow,Required,Bool.false_eq_true,↓reduceIte,Array.size_append,Array.toList_append] at a b ⊢
  obtain ⟨size,_,_,rfl,left,rfl⟩ := a
  obtain ⟨len,_,_,rfl,right,rfl⟩ := b
  exact ⟨by omega,_,_,rfl,appendCells left right rfl,rfl⟩

/-- The grammar groups adjacent cells up to the next comma. A single
    binder selects one row for each cell of this grammatical sequence. -/
private theorem entries (valid : StaticSchema g) (src : Input s)
    (h : Series (Row tuple n) (Separator lines (!tuple && n == 1)) s rs t)
    (positive : 0 < n) :
    ∃ m xs u v, 0 < m ∧ Row tuple m s xs u ∧ Syntax g (many (literal "," ⋅ staticItem)) u v ∧
      Separator lines (!tuple && n == 1) v false t := by
  induction h with
  | last row end_ =>
    exact ⟨_,_,_,_,positive,row,.none,end_⟩
  | next row more _ ih =>
    rcases continuation more with ⟨comma,rfl⟩ | ⟨plain,rfl⟩
    · have input := (src.span (row.span positive).1).advance
      obtain ⟨_,_,_,_,size,head,b,c⟩ := ih input
      exact ⟨_,_,_,_,positive,row,((Syntax.literal comma).seq (tableRow valid input head size)).more b,c⟩
    · obtain ⟨m,_,_,_,size,head,b,c⟩ := ih (src.span (row.span positive).1)
      simp at plain
      cases plain.1
      exact ⟨n+m,_,_,_,by omega,adjacent row head,b,c⟩

theorem items (valid : StaticSchema g) (src : Input s)
    (h : Series (Row tuple n) (Separator lines (!tuple && n == 1)) s rs t) (positive : 0 < n) :
    ∃ v, Syntax g (ref "family-lines") s v ∧ Separator lines (!tuple && n == 1) v false t := by
  obtain ⟨_,_,_,_,size,row,b,end_⟩ := entries valid src h positive
  let a := tableRow valid src row size
  exact ⟨_,(a.seq b).grant (valid.rules _ (sequence staticItem) (by simp [staticShapes])),end_⟩

theorem table (valid : StaticSchema g) (src : Input s) (h : Literal n s rows t) (tail : TightEnd t)
    (positive : 0 < n) : Syntax g (ref "family-rows") s t := by
  have parsed : Syntax g bracket s t := by
    obtain ⟨left,entries_⟩ := h
    split at entries_
    · rename_i right
      rw [←entries_.2]
      exact (Syntax.literal left).seq (Syntax.absent.seq (Syntax.literal right))
    · obtain ⟨_,payload,sep⟩ := items valid src.advance entries_ positive
      obtain ⟨right,rfl⟩ := closed sep tail
      exact (Syntax.literal left).seq ((payload.seq .absent).present.seq (Syntax.literal right))
  exact parsed.grant (valid.rules _ _ (by simp [staticShapes]))

/-- Named declaration and statement rows use the same optional opening. -/
theorem namedCollection (valid : StaticSchema g) (src : Input s) (h : ByName env tuple n s rows t) :
    Syntax g (ref "family-rows") s t ∧ Syntax g (ref "family-body-rows") s t := by
  obtain ⟨_,_,u,product,path,tail,_⟩ := h
  simp [RowPath,(src.at_ rfl).separate] at path
  have root := (path.grammar src.labels).grant (valid.cells "place-path" catalogPath (by simp [values]))
  have key := root.grant (valid.cells "catalog-name" (ref "place-path") (by simp [values]))
  have parsed : Syntax g namedRows s t := by
    cases product
    · rw [←tail.2]
      exact key.seq .absent
    · exact key.seq (fieldsSyntax tail).present
  have selector := parsed.grant (valid.rules "named-rows" namedRows (by simp [staticShapes]))
  have rows := selector.grant (valid.rules "family-rows" _ (by simp [staticShapes]))
  exact ⟨rows,rows.grant (valid.rules _ _ (by simp [staticShapes]))⟩

private theorem bound (valid : StaticSchema g) (src : RangeBound none s n) : Syntax g (ref "family-bound") s (advance s) := by
  have num : Syntax g (.token "INT") s (advance s) :=
    .lexical ((Grammar.Lexical.integer_iff _).mpr ⟨n,src.2⟩)
  exact num.grant (valid.rules _ _ (by simp [staticShapes]))

theorem count (valid : StaticSchema g) (src : Counted n s rows t) : Syntax g (ref "family-rows") s t := by
  obtain ⟨_,_,dots,_,lo,hi,rfl,_⟩ := src
  have begin : Syntax g (optional (ref "family-bound")) s dots ∧ RangeMark (token dots) := by
    unfold RangeStart at lo
    split at lo
    · rw [←lo.2]; exact ⟨.absent,by assumption⟩
    · rw [←lo.2.2]; exact ⟨(bound valid lo.2.1).present,lo.1.1⟩
  have op : Syntax g rangeOp dots (advance dots) :=
    begin.2.elim (fun h => (Syntax.literal h).left) (fun h => (Syntax.literal h).right)
  let seq := begin.1.seq (op.seq (bound valid hi))
  let range := seq.grant (valid.rules "family-range" counted (by simp [staticShapes]))
  exact range.grant (valid.rules _ _ (by simp [staticShapes]))

theorem static (valid : StaticSchema g) (src : Input s) (h : Header none s f t) (tail : TightEnd t) :
    Syntax g (ref "static-header") s t := by
  obtain ⟨kw,for_,_,v,_,ps,⟨mark,_⟩,tb,_⟩ := h
  have name := selectionHead valid.toSchema ps
  have raw := (src.advance.advance.span ps.span.1).advance
  have rows_ : Syntax g (ref "family-rows") (advance v) t := by
    rcases tb with num | ⟨_,lit | ⟨_,bad,_⟩⟩
    · exact count valid num
    · exact table valid raw lit tail ps.fields
    · cases bad
  have rule : Syntax g staticHead s t :=
    (Syntax.literal kw).seq ((Syntax.literal for_).seq (name.seq ((Syntax.literal mark).seq rows_)))
  exact rule.grant (valid.rules _ _ (by simp [staticShapes]))

end Form

end ViveProofs.Parser.Family
