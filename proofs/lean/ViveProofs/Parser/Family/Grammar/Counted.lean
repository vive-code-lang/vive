-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Header
import ViveProofs.Parser.Family.Grammar.Input
import ViveProofs.Grammar.Layout.Bounds

/-! The multiline layout certificate applies to a bracketed table. A
    counted selection has no such delimiter in its header. -/
namespace ViveProofs.Parser.Family.Form
open Vive.Surface

def NoOpening (s : Cursor) := ∀ x ∈ s.tokens.toList.dropLast.drop s.pos, x.text ≠ "["

namespace NoOpening

theorem done_ (h : t.pos + 1 = t.tokens.size) : NoOpening t := by
  have exhausted : t.tokens.toList.dropLast.length ≤ t.pos := by simp; omega
  simp [NoOpening,List.drop_eq_nil_of_le exhausted]

theorem head (tail : NoOpening (advance s)) (here : (token s).text ≠ "[") : NoOpening s := by
  by_cases live : s.pos < s.tokens.toList.dropLast.length
  · unfold NoOpening
    rw [List.drop_eq_getElem_cons live]
    refine List.forall_mem_cons.mpr ⟨?_,tail⟩
    have bound : s.pos < s.tokens.size := by simp at live; omega
    simpa [token,bound] using here
  · simp [NoOpening,List.drop_eq_nil_of_le (Nat.le_of_not_gt live)]

theorem probe (h : Probe flag sym s b t) (safe : sym ≠ "[") (tail : NoOpening t) : NoOpening s := by
  unfold Probe at h
  split at h
  next yes =>
    rw [←h.2] at tail
    exact tail.head (by rw [eq_of_beq (Bool.and_eq_true_iff.mp yes).2]; exact safe)
  next => rw [h.2]; exact tail

private theorem more (h : MoreNames tuple true s b t) (tail : NoOpening t) : NoOpening s := by
  cases tuple
  · rw [h.same]; exact tail
  · exact probe h (by decide) tail

private theorem valid (v : validName x) : x ≠ "[" := by
  rintro rfl
  have no : validName "[" = false := by decide +kernel
  rw [no] at v
  contradiction

private theorem param (h : Binder false s name t) (plain : PlainNames s) (tail : NoOpening t) : NoOpening s := by
  have good := h.1
  rw [←h.2.2] at tail
  unfold binderEnd at tail
  split at tail
  next mark =>
    simp only [mark,↓reduceIte] at good
    exact ((tail.head (by simp [good.2])).head (valid (plain.advance _ good.1))).head (by simp [mark])
  next normal =>
    simp [normal] at good
    exact tail.head (valid (plain _ good))

private theorem names (h : Series (Binder false) (MoreNames tuple true) s ns t)
    (plain : PlainNames s) (tail : NoOpening t) : NoOpening s := by
  induction h with
  | last x cap => exact param x plain (more cap tail)
  | next x cap _ ih =>
    exact param x plain (more cap (ih (plain.span (x.span.1.trans cap.span)) tail))

theorem params (h : Parameters tuple s ns t false true) (plain : PlainNames s) (tail : NoOpening t) : NoOpening s := by
  obtain ⟨_,u,items,mark⟩ := h
  apply names items plain
  cases tuple
  · rwa [mark]
  · rw [←mark.2] at tail; exact tail.head (by simp [mark.1])

theorem bindings (h : Head false s b t) (plain : PlainNames s) (tail : NoOpening t) : NoOpening s := by
  obtain ⟨_,_,op,index,ps,_⟩ := h
  have p := plain.span op.span
  have rest := params ps (p.span index.span) tail
  apply probe op (by decide)
  unfold Ordinal at index
  split at index
  · rwa [index.2]
  · obtain ⟨_,_,idx,comma,_,rfl⟩ := index
    exact param idx p (rest.head (by simp [comma]))

private theorem bound (h : RangeBound none s n) : (token s).text ≠ "[" := by
  intro bad
  have digit : (token s).text.front.isDigit = true := h.1
  have no : "[".front.isDigit = false := by decide +kernel
  rw [bad,no] at digit
  contradiction

theorem count (h : Counted n s rows t) (tail : NoOpening t) : NoOpening s := by
  obtain ⟨_,_,dots,_,lo,hi,rfl,_⟩ := h
  have last := tail.head (bound hi)
  have mark (t : Token) (ok : RangeMark t) : t.text ≠ "[" := by
    rcases ok with h | h <;> simp [h]
  unfold RangeStart at lo
  split at lo
  · rw [←lo.2] at last; exact last.head (mark _ (by assumption))
  · rw [←lo.2.2] at last
    exact (last.head (mark _ lo.1.1)).head (bound lo.2.1)

theorem excludes (h : NoOpening {path,tokens:=ts}) : ¬ Grammar.Layout.Spaced ts.toList.dropLast := by
  intro geo
  cases row : ts.toList.dropLast with
  | nil => simp [row,Grammar.Layout.Spaced] at geo
  | cons x xs =>
    rw [row] at geo
    obtain ⟨margin,opened,_⟩ := geo
    have hit := (Bool.and_eq_true_iff.mp opened).2
    cases last : (xs.takeWhile (fun (t : Token) => t.line == x.line)).getLast? with
    | none => simp [margin,last] at hit
    | some t =>
      have op : t.text = "[" := by simpa [margin,last] using hit
      have mem := List.mem_of_getLast? last
      have into : t ∈ xs := by simpa using List.mem_append_left (xs.dropWhile (fun (v : Token) => v.line == x.line)) mem
      exact h t (by simp [row,into]) op

end NoOpening
end ViveProofs.Parser.Family.Form
