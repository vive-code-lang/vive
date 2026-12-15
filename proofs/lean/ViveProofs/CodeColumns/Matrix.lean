-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Values
import ViveProofs.Text.Scan

namespace ViveProofs.CodeColumns
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns
open Vive.Core.Result (bind_ok)

open Vive.Source (Line)

/-- An original line with its resolved cells, before the rows are transposed
    to generate individual numeric tables. -/
structure Material where
  source : Line
  values : List String

def memberName (row : Line) := (row.words.head!.splitOn "=").head!
def Material.header (item : Material) := line item.source (memberName item.source :: item.values)
def Material.entry (item : Material) (i : Nat) := line item.source [item.values[i]!]

def Valid (codes : Codes) (fields : Array Column) (m : Material) : Prop :=
  m.source.words ≠ [] ∧ m.source.words.tail.length = fields.size ∧
  Values codes fields 0 m.source.words.tail m.values

theorem Valid.size (h : Valid codes fields m) : m.values.length = fields.size :=
  h.2.2.length.symm.trans h.2.1

theorem Valid.cell (h : Valid codes fields m) (index : i < fields.size) :
    Meaning codes fields[i]! m.source.words.tail[i]! m.values[i]! := by
  simpa using h.2.2.get i (h.2.1.symm ▸ index)

def Material.row (m : Material) : Row := ⟨m.header,m.values.toArray⟩

theorem row_read_iff (src : Line) (acc : Array Row) :
    Row.read codes fields.toList fields.size locate acc src = .ok out ↔
    ∃ vs, Valid codes fields ⟨src,vs⟩ ∧ out = acc.push (Material.mk src vs).row := by
  unfold Row.read Valid
  cases names : src.words with
  | nil => simp [names,invalidCodeRow,Vive.Surface.failAt]
  | cons key items =>
    have name : Vive.Text.before key '=' = memberName src := by
      rw [memberName,names,Text.before_eq,Text.takeWhile]
      exact (Text.splitOn_head key '=').symm
    simp only [name]
    by_cases arity : items.length = fields.size
    · simp only [names,beq_iff_eq,beq_self_eq_true,arity,↓reduceIte,pure_bind,List.tail_cons,
        List.cons_ne_nil,ne_eq,not_false_eq_true,true_and]
      constructor
      · intro pass
        obtain ⟨values,read,done⟩ := bind_ok pass
        refine ⟨values.toList,(fold_cells items arity).mp read,?_⟩
        simpa [Material.row,Material.header,line] using (Except.ok.inj done).symm
      · rintro ⟨vs,good,rfl⟩
        have ok : readCells fields.toList items (Array.mkEmpty fields.size) (cell codes (locate src)) =
            .ok vs.toArray := (fold_cells items arity).mpr good
        rw [ok]
        simp [Material.row,Material.header,line,pure,Except.pure,bind,Except.bind]
    · simp [names,arity,invalidCodeRow,Vive.Surface.failAt,bind,Except.bind]

def MatrixData (codes : Codes) (fields : Array Column) (lines : List Line) (rows : List Material) : Prop :=
  rows.map Material.source = lines ∧ ∀ m ∈ rows, Valid codes fields m

theorem matrix_iff (lines : List Line) (acc : Array Row) :
    lines.foldlM (Row.read codes fields.toList fields.size locate) acc = .ok out ↔
    ∃ rows, MatrixData codes fields lines rows ∧ out.toList = acc.toList ++ rows.map Material.row := by
  induction lines generalizing acc with
  | nil =>
    constructor
    · intro pass
      cases pass
      exact ⟨[],by simp [MatrixData],by simp⟩
    · rintro ⟨rows,⟨nil,_⟩,eq⟩
      have empty : rows = [] := by simpa using nil
      exact congrArg Except.ok (Array.toList_inj.mp (by simpa [empty] using eq.symm))
  | cons src xs ih =>
    rw [List.foldlM_cons]
    constructor
    · intro pass
      obtain ⟨_,first,tail⟩ := bind_ok pass
      obtain ⟨vs,valid,rfl⟩ := (row_read_iff ..).mp first
      obtain ⟨ms,⟨source,all⟩,eq⟩ := (ih _).mp tail
      exact ⟨⟨src,vs⟩ :: ms,⟨by simp [source],List.forall_mem_cons.mpr ⟨valid,all⟩⟩,by simpa using eq⟩
    · rintro ⟨rows,⟨source,valid⟩,eq⟩
      cases rows with
      | nil => contradiction
      | cons r rs =>
        obtain ⟨rfl,tail⟩ := List.cons.inj source
        obtain ⟨v,more⟩ := List.forall_mem_cons.mp valid
        rw [(row_read_iff (locate := locate) ..).mpr ⟨r.values,v,rfl⟩]
        exact (ih _).mpr ⟨rs,⟨tail,more⟩,by simpa using eq⟩

end ViveProofs.CodeColumns
