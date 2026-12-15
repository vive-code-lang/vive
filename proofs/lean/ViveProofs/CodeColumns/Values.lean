-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns
import ViveProofs.CodeColumns.Layout

namespace ViveProofs.CodeColumns
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns
open Vive.Core.Result (bind_ok)

open Vive.Source (Line)

def Meaning (codes : Codes) (col : Column) (raw text : String) : Prop :=
  match col.encoding with
  | .floating p => Literal raw ∧ text = toString (encoded p raw).toNat
  | .unsigned w => ∃ n, Unsigned codes w raw n ∧ n < 2^w.bits ∧ text = toString n
  | .bytes => ∃ bytes, Grammar.ByteCells.Literal raw bytes ∧ text = Text.Hex.encode bytes

theorem cell_iff (codes : Codes) (col : Column) :
    cell codes site col raw = .ok text ↔ Meaning codes col raw text := by
  rcases col with ⟨name,field, _ | w | p⟩
  · exact bytes_iff ..
  · exact number_iff ..
  · exact floating_iff ..

inductive Values (codes : Codes) (fields : Array Column) : Nat → List String → List String → Prop
  | nil : Values codes fields i [] []
  | next (good : Meaning codes fields[i]! item text) (more : Values codes fields (i+1) xs ys) :
      Values codes fields i (item::xs) (text::ys)

theorem Values.length (h : Values codes fields i xs ys) : xs.length = ys.length := by
  induction h <;> simp_all

theorem Values.get (h : Values codes fields i xs ys) (j : Nat) (bound : j < xs.length) :
    Meaning codes fields[i+j]! xs[j]! ys[j]! := by
  induction h generalizing j with
  | nil => contradiction
  | next good _ ih =>
    cases j with
    | zero => simpa using good
    | succ j => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih j (by simpa using bound)

def line (src : Line) (values : List String) := {src with content := .text values}

theorem readCells_iff (f : α → String → Except String String) (cols : List α) (xs : List String) (start : Array String) :
    readCells cols xs start f = .ok out ↔ ∃ vs,
      (cols.zip xs).mapM (fun (col,x) => f col x) = .ok vs ∧ out.toList = start.toList ++ vs := by
  unfold readCells
  rw [Vive.Analysis.Indexed.foldPairsM_unindexed]
  generalize cols.zip xs = ps
  induction ps generalizing start with
  | nil => simp [eq_comm,Array.toList_inj,pure,Except.pure]
  | cons p ps ih =>
    rw [List.forIn_cons,List.mapM_cons]
    cases read : f p.1 p.2 with
    | error e => simp [read,bind,Except.bind]
    | ok v =>
      simp only [read,bind,Except.bind,pure,Except.pure] at ih ⊢
      rw [ih]
      cases ps.mapM (fun (c,x) => f c x) <;> simp

private theorem pairs_iff (items : List String) (at_ : i + items.length = fields.size) :
    ((fields.toList.drop i).zip items).mapM (fun (col,x) => cell codes site col x) = .ok vs ↔
      Values codes fields i items vs := by
  induction items generalizing i vs with
  | nil =>
    simp only [List.zip_nil_right,List.mapM_nil]
    constructor
    · intro pass; cases pass; exact .nil
    · intro valid; cases valid; rfl
  | cons x xs ih =>
    have live : i < fields.size := by simp at at_; omega
    have tail {us : List String} := ih (vs := us) (i := i+1) (by simp at at_; omega)
    rw [List.drop_eq_getElem_cons (by simpa using live),Array.getElem_toList,
      ←getElem!_pos fields i live,List.zip_cons_cons,List.mapM_cons]
    constructor
    · intro pass
      obtain ⟨v,read,rest⟩ := bind_ok pass
      obtain ⟨_,more,eq⟩ := bind_ok rest
      cases eq
      exact .next ((cell_iff ..).mp read) (tail.mp more)
    · intro valid
      cases valid with
      | next first more =>
        dsimp only
        rw [(cell_iff (site := site) ..).mpr first,tail.mpr more]
        rfl

theorem fold_cells (items : List String) (width : items.length = fields.size) :
    readCells fields.toList items (Array.mkEmpty fields.size) (cell codes site) = .ok out ↔
      Values codes fields 0 items out.toList := by
  rw [readCells_iff]
  have pair (vs) := pairs_iff (codes := codes) (site := site) (fields := fields) (vs := vs) (i := 0) items (by simpa)
  simp only [List.drop_zero] at pair
  simp [pair,Array.mkEmpty,Array.emptyWithCapacity]

end ViveProofs.CodeColumns
