-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Parameters
import ViveProofs.Parser.Family.Value

/-! Reading the values of a row consumes precisely one cell per parameter
    with commas inside a parenthesized row or bare cells in a grouped row. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

inductive RowCells (item : Reading α) (comma : Bool) : Bool → Reading (List α)
  | nil : RowCells item comma flag s [] s
  | cons (mark : Required flag "," s u) (cell : item u x v) (rest : RowCells item comma comma v xs t) :
      RowCells item comma flag s (x :: xs) t

abbrev Entries (item : Reading α) := RowCells item true

section
variable {reader : Parse α} {item : Reading α}

private theorem cell_step (reading : ∀ {s w t}, Reads reader s w t ↔ item s w t) {acc : Array α} :
    Reads (Frame.Family.cells reader (n+1) acc comma) s out t ↔
      ∃ u x v, Required (comma && !acc.isEmpty) "," s u ∧ item u x v ∧ Reads (Frame.Family.cells reader n (acc.push x) comma) v out t := by
  rw [Frame.Family.cells]
  cases comma <;> cases e : acc.isEmpty <;> simp [e,Required,reading,and_assoc,exists_and_left]

private theorem accumulated (reading : ∀ {s w t}, Reads reader s w t ↔ item s w t) {acc : Array α} :
    Reads (Frame.Family.cells reader n acc comma) s out t ↔
      ∃ xs, RowCells item comma (comma && !acc.isEmpty) s xs t ∧ xs.length = n ∧ out.toList = acc.toList ++ xs := by
  induction n generalizing acc s with
  | zero =>
    rw [Frame.Family.cells,reads_pure]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨[],.nil,rfl,by simp⟩
    · rintro ⟨xs,h,zero,eq⟩
      cases List.eq_nil_of_length_eq_zero zero
      cases h
      exact ⟨Array.toList_inj.mp (by simpa using eq.symm),rfl⟩
  | succ n ih =>
    rw [cell_step reading]
    constructor
    · rintro ⟨u,x,v,mark,cell,tail⟩
      obtain ⟨xs,rest,len,eq⟩ := ih.mp tail
      exact ⟨x::xs,.cons mark cell (by simpa [Array.isEmpty] using rest),by simp [len],by simpa using eq⟩
    · rintro ⟨xs,h,len,eq⟩
      cases h with
      | nil => cases len
      | cons mark cell rest =>
        refine ⟨_,_,_,mark,cell,ih.mpr ⟨_,?_,by simpa using len,by simpa using eq⟩⟩
        simpa [Array.isEmpty] using rest

theorem fields_iff (reading : ∀ {s w t}, Reads reader s w t ↔ item s w t) :
    Reads (Frame.Family.cells reader n #[] comma) s xs t ↔ RowCells item comma false s xs.toList t ∧ xs.size = n := by
  rw [accumulated reading]
  simp

theorem entries_iff (reading : ∀ {s w t}, Reads reader s w t ↔ item s w t) :
    Reads (Frame.Family.cells reader n #[]) s xs t ↔ Entries item false s xs.toList t ∧ xs.size = n :=
  fields_iff reading

end

abbrev Cells := Entries RowValue

theorem cells_iff :
    Reads (Frame.Family.cells Frame.Family.rowValue n #[]) s xs t ↔ Cells false s xs.toList t ∧ xs.size = n :=
  entries_iff rowValue_iff

theorem RowCells.span (h : RowCells RowValue comma flag s xs t) : Span s t := by
  induction h with
  | nil => exact .refl
  | cons mark v _ ih => exact mark.span.trans (v.span.1.trans ih)

theorem RowCells.moves (h : RowCells RowValue comma flag s xs t) (nonempty : xs ≠ []) : s.pos < t.pos := by
  cases h with
  | nil => exact False.elim (nonempty rfl)
  | cons mark cell rest =>
    exact Nat.lt_of_le_of_lt mark.span.2 (Nat.lt_of_lt_of_le cell.span.2 (RowCells.span rest).2)

theorem Cells.span (h : Cells flag s xs t) : Span s t := RowCells.span h

theorem Cells.moves (h : Cells flag s xs t) (nonempty : xs ≠ []) : s.pos < t.pos := RowCells.moves h nonempty

def ItemRow (item : Reading α) (tuple : Bool) (arity : Nat) (s : Cursor) (xs : Array α) (t : Cursor) :=
  xs.size = arity ∧ ∃ u v, Required tuple "(" s u ∧ RowCells item tuple false u xs.toList v ∧ Required tuple ")" v t

abbrev Row := ItemRow RowValue

theorem readRow_iff {item : Reading α} (rule : ∀ {s x t}, Reads reader s x t ↔ item s x t) :
    Reads (Frame.Family.readRow reader tuple n) s xs t ↔ ItemRow item tuple n s xs t := by
  simp only [Frame.Family.readRow,require_then,reads_bind,reads_pure,fields_iff rule,ItemRow]
  constructor
  · rintro ⟨u,left,_,v,⟨cells,len⟩,_,right,rfl,rfl⟩
    exact ⟨len,u,v,left,cells,right⟩
  · rintro ⟨len,u,v,left,cells,right⟩
    exact ⟨u,left,xs,v,⟨cells,len⟩,t,right,rfl,rfl⟩

theorem row_iff : Reads (Frame.Family.row tuple n) s xs t ↔ Row tuple n s xs t := readRow_iff rowValue_iff

def LocatedValue (s : Cursor) (x : String × Frame.CellSite) (t : Cursor) :=
  RowValue s x.1 t ∧ x.2 = Frame.Family.cellSite s t.pos x.1

theorem locatedValue_iff : Reads Frame.Family.locatedValue s x t ↔ LocatedValue s x t := by
  obtain ⟨name,site⟩ := x
  simp [Frame.Family.locatedValue,LocatedValue,rowValue_iff,eq_comm,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,_,item,rfl,rfl,eq⟩; exact ⟨item,eq⟩
  · rintro ⟨item,eq⟩; exact ⟨name,t,item,rfl,rfl,eq⟩

private theorem rowCellsValues (h : RowCells LocatedValue comma flag s xs t) :
    RowCells RowValue comma flag s (xs.map Prod.fst) t := by
  induction h with
  | nil => exact .nil
  | cons mark cell _ ih => exact .cons mark cell.1 ih

theorem ItemRow.values (h : ItemRow LocatedValue tuple n s xs t) : Row tuple n s (xs.map Prod.fst) t := by
  obtain ⟨len,u,v,left,items,right⟩ := h
  exact ⟨by simpa using len,u,v,left,by simpa using rowCellsValues items,right⟩

theorem Row.span (h : Row tuple n s xs t) (positive : 0 < n) : Span s t ∧ s.pos < t.pos := by
  obtain ⟨len,u,v,left,cells,right⟩ := h
  have nonempty : xs.toList ≠ [] := by
    intro eq
    have zero := congrArg List.length eq
    simp only [Array.length_toList,List.length_nil] at zero
    omega
  exact ⟨left.span.trans (cells.span.trans right.span),
    Nat.lt_of_le_of_lt left.span.2 (Nat.lt_of_lt_of_le (cells.moves nonempty) right.span.2)⟩

end ViveProofs.Parser.Family
