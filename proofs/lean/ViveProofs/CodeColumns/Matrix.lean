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

structure Effect (fields : Array Column) (b a : Matrix) (rows : List Material) : Prop where
  width : a.tables.size = fields.size
  names : a.rows.toList = b.rows.toList ++ rows.map Material.header
  tables : ∀ j, j < fields.size → fields[j]!.width.isSome →
    a.tables[j]!.toList = b.tables[j]!.toList ++ rows.map (·.entry j)

private theorem Effect.empty (width : b.tables.size = fields.size) : Effect fields b b [] :=
  ⟨width,by simp,by simp⟩

private theorem Effect.prepend (fst : Effect fields b mid [m]) (rest : Effect fields mid a rows) :
    Effect fields b a (m::rows) := by
  refine ⟨rest.width,by simp [rest.names,fst.names],?_⟩
  intro j bound number
  simp [rest.tables j bound number,fst.tables j bound number]

private def seed (b : Matrix) (src : Line) : Row := ⟨#[memberName src],b.tables⟩
private def finish (b : Matrix) (src : Line) (filled : Row) : Matrix :=
  ⟨b.rows.push (line src filled.values.toList),filled.tables⟩

private theorem Effect.one (width : b.tables.size = fields.size) (values : vs.length = fields.size)
    (h : Built fields src 0 vs (seed b src) row) : Effect fields b (finish b src row) [⟨src,vs⟩] := by
  refine ⟨h.width.trans width,?_,?_⟩
  · simp [finish,Material.header,h.values,seed]
  · intro j bound number
    simp only [finish,Material.entry,List.map_singleton]
    rw [h.column width values j bound number]
    simp [seed]

private theorem append_eq (src : Line) (b : Matrix) :
    Matrix.append codes fields locate b src = .ok a ↔
      src.words ≠ [] ∧ src.words.tail.length = fields.size ∧
      ∃ row, (src.words.tail.zipIdx.foldlM (Row.append codes fields src (locate src)) (seed b src)) = .ok row ∧
        a = finish b src row := by
  unfold Matrix.append
  cases tokens : src.words with
  | nil => simp [invalidCodeRow,Vive.Surface.failAt]
  | cons key items =>
    have name : Vive.Text.before key '=' = (key.splitOn "=").head! := by
      rw [Text.before_eq,Text.takeWhile]
      exact (Text.splitOn_head key '=').symm
    simp only [name]
    by_cases arity : items.length = fields.size
    · simp only [beq_iff_eq,arity,↓reduceIte,pure_bind,seed,memberName,tokens,List.tail_cons,show (key::items).head! = key by rfl]
      cases read : items.zipIdx.foldlM (Row.append codes fields src (locate src)) ⟨#[(key.splitOn "=").head!],b.tables⟩ <;>
        simp [read,arity,bind,Except.bind,pure,Except.pure,finish,line,eq_comm]
    · simp [arity,invalidCodeRow,Vive.Surface.failAt,bind,Except.bind]

theorem append_sound (width : b.tables.size = fields.size)
    (ok : Matrix.append codes fields locate b src = .ok a) :
    ∃ vs, Valid codes fields ⟨src,vs⟩ ∧ Effect fields b a [⟨src,vs⟩] := by
  obtain ⟨full,arity,_,rows,rfl⟩ := (append_eq ..).mp ok
  obtain ⟨vs,vals,built⟩ := fold_cells _ rows
  have good : Valid codes fields ⟨src,vs⟩ := ⟨full,arity,vals⟩
  exact ⟨vs,good,Effect.one width good.size built⟩

theorem append_complete (width : b.tables.size = fields.size) (h : Valid codes fields m) :
    ∃ a, Matrix.append codes fields locate b m.source = .ok a ∧ Effect fields b a [m] := by
  obtain ⟨row,pass,built⟩ := h.2.2.fold (src := m.source) (site := locate m.source) (seed b m.source)
  exact ⟨_,(append_eq ..).mpr ⟨h.1,h.2.1,_,pass,rfl⟩,Effect.one width h.size built⟩

def MatrixData (codes : Codes) (fields : Array Column) (lines : List Line) (rows : List Material) : Prop :=
  rows.map Material.source = lines ∧ ∀ m ∈ rows, Valid codes fields m

theorem matrix_sound (lines : List Line) (width : b.tables.size = fields.size)
    (ok : lines.foldlM (Matrix.append codes fields locate) b = .ok out) :
    ∃ rows, MatrixData codes fields lines rows ∧ Effect fields b out rows := by
  induction lines generalizing b with
  | nil => cases ok; exact ⟨[],by simp [MatrixData], Effect.empty width⟩
  | cons src rest ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_,pass,tail⟩ := bind_ok ok
    obtain ⟨vs,valid,first⟩ := append_sound width pass
    obtain ⟨ms,⟨eq,all⟩,more⟩ := ih first.width tail
    refine ⟨⟨src,vs⟩ :: ms,⟨by simp [eq],?_⟩,first.prepend more⟩
    simpa only [List.forall_mem_cons] using And.intro valid all

theorem matrix_complete (width : b.tables.size = fields.size) (h : MatrixData codes fields src rows) :
    ∃ out, src.foldlM (Matrix.append codes fields locate) b = .ok out ∧ Effect fields b out rows := by
  obtain ⟨rfl,valid⟩ := h
  induction rows generalizing b with
  | nil => exact ⟨_,rfl,Effect.empty width⟩
  | cons x xs ih =>
    obtain ⟨ok,tail⟩ := List.forall_mem_cons.mp valid
    obtain ⟨_,pass,step⟩ := append_complete (locate := locate) width ok
    obtain ⟨out,rest,more⟩ := ih step.width tail
    refine ⟨out,?_,step.prepend more⟩
    rw [List.map_cons,List.foldlM_cons,pass]
    exact rest

end ViveProofs.CodeColumns
