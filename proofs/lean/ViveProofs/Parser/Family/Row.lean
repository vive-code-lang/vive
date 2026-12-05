-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Parameters
import ViveProofs.Parser.Family.Value

/-! Reading the values of a row consumes precisely one cell per parameter
    with a comma before each cell after the first. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

inductive Entries (item : Reading String) : Bool → Reading (List String)
  | nil : Entries item flag s [] s
  | cons (mark : Required flag "," s u) (cell : item u x v) (rest : Entries item true v xs t) :
      Entries item flag s (x :: xs) t

section
variable {reader : Parse String} {item : Reading String}

private theorem cell_step (reading : ∀ {s w t}, Reads reader s w t ↔ item s w t) {acc : Array String} :
    Reads (Frame.Family.cells reader (n+1) acc) s out t ↔
      ∃ u x v, Required (!acc.isEmpty) "," s u ∧ item u x v ∧ Reads (Frame.Family.cells reader n (acc.push x)) v out t := by
  rw [Frame.Family.cells]
  cases e : acc.isEmpty <;> simp [e,Required,reading,and_assoc,exists_and_left]

private theorem accumulated (reading : ∀ {s w t}, Reads reader s w t ↔ item s w t) {acc : Array String} :
    Reads (Frame.Family.cells reader n acc) s out t ↔
      ∃ xs, Entries item (!acc.isEmpty) s xs t ∧ xs.length = n ∧ out.toList = acc.toList ++ xs := by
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

theorem entries_iff (reading : ∀ {s w t}, Reads reader s w t ↔ item s w t) :
    Reads (Frame.Family.cells reader n #[]) s xs t ↔ Entries item false s xs.toList t ∧ xs.size = n := by
  rw [accumulated reading]
  simp

end

abbrev Cells := Entries Value

theorem cells_iff :
    Reads (Frame.Family.cells Frame.Family.value n #[]) s xs t ↔ Cells false s xs.toList t ∧ xs.size = n :=
  entries_iff value_iff

theorem Cells.span (h : Cells flag s xs t) : Span s t := by
  induction h with
  | nil => exact .refl
  | cons mark v _ ih => exact mark.span.trans (v.span.1.trans ih)

theorem Cells.moves (h : Cells flag s xs t) (nonempty : xs ≠ []) : s.pos < t.pos := by
  cases h with
  | nil => exact False.elim (nonempty rfl)
  | cons mark cell rest =>
    exact Nat.lt_of_le_of_lt mark.span.2 (Nat.lt_of_lt_of_le cell.span.2 (Cells.span rest).2)

def Row (tuple : Bool) (arity : Nat) (s : Cursor) (xs : Array String) (t : Cursor) :=
  xs.size = arity ∧ ∃ u v, Required tuple "(" s u ∧ Cells false u xs.toList v ∧ Required tuple ")" v t

theorem row_iff : Reads (Frame.Family.row tuple n) s xs t ↔ Row tuple n s xs t := by
  simp only [Frame.Family.row,require_then,reads_bind,reads_pure,cells_iff,Row]
  constructor
  · rintro ⟨u,left,_,v,⟨cells,len⟩,_,right,rfl,rfl⟩
    exact ⟨len,u,v,left,cells,right⟩
  · rintro ⟨len,u,v,left,cells,right⟩
    exact ⟨u,left,xs,v,⟨cells,len⟩,t,right,rfl,rfl⟩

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
