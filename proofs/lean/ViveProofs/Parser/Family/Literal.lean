-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Row

/-! The literal family table is bracketed. A trailing comma is
    accepted when its closing bracket begins a later line in a table
    whose first cell begins after the opening line. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

def Later (s : Cursor) := decide ((token s).line < (token (advance s)).line)

def Separator (lines scalar : Bool) (s : Cursor) (more : Bool) (t : Cursor) :=
  if (token s).text = "]" then more = false ∧ advance s = t
  else if scalar && (token s).text != "," && (token s).text != "<eof>" then more = true ∧ s = t
  else (token s).text = "," ∧
    if lines && Later s && (token (advance s)).text == "]" then more = false ∧ advance (advance s) = t
    else more = true ∧ advance s = t

theorem separator_iff : Reads (Frame.Family.separator lines scalar) s b t ↔ Separator lines scalar s b t := by
  unfold Frame.Family.separator Separator
  by_cases close : (token s).text = "]"
  · cases b <;> simp [close]
  · by_cases plain : scalar = true ∧ (token s).text ≠ "," ∧ (token s).text ≠ "<eof>"
    · cases b <;> simp [close,plain,and_assoc,exists_and_left]
    · by_cases nl : lines = true ∧ (token s).line < (token (advance s)).line
      · by_cases trailing : (token (advance s)).text = "]" <;>
          cases b <;> simp [close,plain,trailing,Later,nl.1,nl.2,and_assoc,exists_and_left]
      · cases b <;> simp [close,plain,Later,nl,and_assoc,exists_and_left]

theorem Separator.span (h : Separator lines scalar s b t) : Span s t := by
  unfold Separator at h
  split at h
  · rw [←h.2]; exact .advance
  · split at h
    · rw [←h.2]; exact .refl
    · split at h
      · rw [←h.2.2]; exact Span.advance.trans .advance
      · rw [←h.2.2]; exact .advance

def tupleRows (s : Cursor) := Frame.Family.tupleRow (advance s)

def ItemLiteral (item : Reading α) (arity : Nat) (s : Cursor) (rows : Array (Array α)) (t : Cursor) :=
  (token s).text = "[" ∧
    if (token (advance s)).text = "]" then rows = #[] ∧ advance (advance s) = t
    else Series (ItemRow item (tupleRows s) arity) (Separator (Later s) (!tupleRows s && arity == 1)) (advance s) rows.toList t

abbrev Literal := ItemLiteral RowValue

theorem readLiteral_iff {item : Reading α} (rule : ∀ {s x t}, Reads reader s x t ↔ item s x t) :
    Reads (Frame.Family.readLiteral reader n) s rows t ↔ ItemLiteral item n s rows t := by
  unfold Frame.Family.readLiteral ItemLiteral
  simp only [reads_bind,reads_peek,reads_expect,and_assoc,exists_and_left,exists_eq_left']
  by_cases close : (token (advance s)).text = "]"
  · simp [close,eq_comm]
  · simp [close,series_as (readRow_iff rule) separator_iff,Later,tupleRows,and_assoc,exists_and_left]

theorem literal_iff : Reads (Frame.Family.literal n) s rows t ↔ Literal n s rows t :=
  readLiteral_iff rowValue_iff

private theorem seriesValues (h : Series (ItemRow LocatedValue tuple n) sep s rows t) :
    Series (Row tuple n) sep s (rows.map (·.map Prod.fst)) t := by
  induction h with
  | last item stop => exact .last item.values stop
  | next item more _ ih => exact .next item.values more ih

theorem ItemLiteral.values (h : ItemLiteral LocatedValue n s rows t) :
    Literal n s (rows.map (·.map Prod.fst)) t := by
  obtain ⟨mark,h⟩ := h
  refine ⟨mark,?_⟩
  split at h <;> simp_all only [ite_true,ite_false]
  · simp
  · simpa using seriesValues h

theorem Literal.span (h : Literal n s rows t) (positive : 0 < n) : Span s t ∧ s.pos < t.pos := by
  have tail : Span (advance s) t := by
    have items := h.2
    split at items
    · rw [←items.2]; exact .advance
    · exact (items.span (fun x => Row.span x positive) Separator.span).1
  exact ⟨Span.advance.trans tail,tail.2⟩

theorem Literal.row (h : Literal n s rows t) (present : xs ∈ rows.toList) : ∃ a b, Row (tupleRows s) n a xs b := by
  have items := h.2
  split at items
  · rw [items.1] at present; cases present
  · exact items.every present

end ViveProofs.Parser.Family
