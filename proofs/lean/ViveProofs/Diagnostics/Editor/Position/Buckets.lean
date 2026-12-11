-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Map

/-! The document’s token buckets preserve exact lexer order within each row. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

open Vive.Surface (Token lexFrame)

abbrev Buckets := Array (Array Token)

def pick (i : Nat) (t : Token) := t.text != "<eof>" && t.line - 1 == i

private def cells (bins : Buckets) (i : Nat) := (bins[i]?.getD #[]).toList

private def append (bins : Buckets) (t : Token) :=
  if t.text == "<eof>" then bins else bins.modify (t.line-1) (·.push t)

private theorem size_same (bins : Buckets) (t : Token) : (append bins t).size = bins.size := by
  unfold append; split <;> simp

private theorem update {bins : Buckets} (inside : i < bins.size) (t : Token) :
    cells (append bins t) i = cells bins i ++ (if pick i t then [t] else []) := by
  by_cases eof : t.text = "<eof>"
  · simp [append,pick,eof]
  by_cases eq : t.line-1 = i <;> simp [cells,append,pick,eof,eq,inside,Array.getElem_modify]

private def move (t : Token) (bins : Buckets) : Id (ForInStep Buckets) :=
  if t.text == "<eof>" then pure (.yield bins) else pure (.yield (bins.modify (t.line-1) (·.push t)))

private theorem moved (bins : Buckets) (t : Token) : move t bins = pure (.yield (append bins t)) := by
  unfold move append; split <;> rfl

private theorem collected (ts : List Token) (bins : Buckets) (h : i < bins.size) :
    cells (Id.run (forIn ts bins move)) i = cells bins i ++ ts.filter (pick i) := by
  induction ts generalizing bins with
  | nil => simp [Id.run]
  | cons t ts ih =>
    rw [List.forIn_cons,moved,pure_bind]
    have bound : i < (append bins t).size := by rw [size_same]; exact h
    rw [ih _ bound,update h]
    cases b : pick i t <;> simp [b]

def initial (d : Document) : Buckets := Array.replicate d.map.positions.size #[]

private theorem rowsOf (ok : lexFrame path text 1 = .ok ts) :
    (Document.parse path text).rows = Id.run (forIn ts (initial (Document.parse path text)) move) := by
  simp only [Document.parse,Document.ofMap,mapSource,ok,initial,Id.run,bind,pure,Id.instMonad]
  rfl

theorem lexed (ok : lexFrame path text 1 = .ok ts) (h : n-1 < (Document.parse path text).map.positions.size) :
    ((Document.parse path text).row n).toList = ts.toList.filter (pick (n-1)) := by
  change cells (Document.parse path text).rows (n-1) = _
  rw [rowsOf ok,←Array.forIn_toList,collected _ _ (by simpa [initial])]
  simp [cells,initial,h]

private theorem extent (ts : List Token) (bins : Buckets) : (Id.run (forIn ts bins move)).size = bins.size := by
  induction ts generalizing bins with
  | nil => rfl
  | cons t ts ih => rw [List.forIn_cons,moved,pure_bind,ih,size_same]

theorem extent_eq (ok : lexFrame path text 1 = .ok ts) :
    (Document.parse path text).rows.size = (Document.parse path text).map.positions.size := by
  rw [rowsOf ok,←Array.forIn_toList,extent]
  simp [initial]

theorem found (ok : lexFrame path text 1 = .ok ts) (mem : t ∈ (Document.parse path text).row n) :
    t ∈ ts ∧ t.text ≠ "<eof>" ∧ t.line - 1 = n - 1 := by
  have h : n-1 < (Document.parse path text).rows.size := by
    by_cases hit : n-1 < (Document.parse path text).rows.size
    · exact hit
    · simp [Document.row,getElem?_neg (Document.parse path text).rows (n-1) hit] at mem
  rw [extent_eq ok] at h
  have item := Array.mem_toList.mpr mem
  rw [lexed ok h] at item
  simpa [pick] using item

end Position

end ViveProofs.Diagnostics.Editor
