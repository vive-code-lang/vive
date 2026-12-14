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

private def put (fields : Array Column) (src : Line) (state : Row) (i : Nat) (v : String) : Row :=
  ⟨state.values.push v,
   if fields[i]!.width.isSome then state.tables.modify i (·.push (line src [v])) else state.tables⟩

private theorem append_iff (state : Row) (pos : state.values.size = i) :
    Row.append codes fields src site state item = .ok out ↔
    ∃ v, Meaning codes fields[i]! item v ∧ out = put fields src state i v := by
  subst i
  constructor
  · intro ok
    obtain ⟨v,read,last⟩ := bind_ok ok
    exact ⟨v,(cell_iff ..).mp read,(Except.ok.inj last).symm⟩
  · rintro ⟨v,valid,rfl⟩
    simp only [Row.append,(cell_iff (site := site) ..).mpr valid]
    rfl

private def offset (start : Nat) (ys : List String) (j : Nat) : Option String :=
  if start ≤ j then ys[j-start]? else none

private def add (src : Line) (col : Column) (v : Option String) (data : Array Line) : Array Line :=
  match col.width,v with
  | some _,some s => data.push (line src [s])
  | _,_ => data

private theorem add_none (src : Line) (col : Column) : add src col none = id := by
  funext data
  unfold add
  cases col.width <;> rfl

private theorem put_eq (state : Row) (i j : Nat) :
    (put fields src state i v).tables[j]? =
      state.tables[j]?.map (add src fields[j]! (if i = j then some v else none)) := by
  by_cases eq : i = j
  · subst j
    unfold put add
    cases fields[i]!.width <;> simp [Array.getElem?_modify]
  · simp only [if_neg eq,add_none]
    unfold put
    split <;> simp [Array.getElem?_modify,eq]

private theorem joined (state : Row) (i j : Nat) :
    (put fields src state i v).tables[j]?.map (add src fields[j]! (offset (i+1) vs j)) =
    state.tables[j]?.map (add src fields[j]! (offset i (v::vs) j)) := by
  rw [put_eq]
  by_cases eq : i = j
  · subst j
    simp [offset,add_none,show ¬i+1 ≤ i by omega]
    rfl
  · simp only [if_neg eq,add_none,Option.map_id]
    by_cases later : i < j
    · have h₁ : i+1 ≤ j := by omega
      have h₂ : i ≤ j := by omega
      have h₃ : j - i ≠ 0 := by omega
      have h₄ : j-i-1 = j-(i+1) := by omega
      simp [offset,List.getElem?_cons,h₁,h₂,h₃,h₄]
    · have h₁ : ¬i ≤ j := by omega
      have h₂ : ¬i+1 ≤ j := by omega
      simp [offset,h₁,h₂]

structure Built (fields : Array Column) (src : Line) (start : Nat) (vs : List String)
    (before after : Row) : Prop where
  values : after.values.toList = before.values.toList ++ vs
  width : after.tables.size = before.tables.size
  stored : ∀ j, after.tables[j]? = before.tables[j]?.map (add src fields[j]! (offset start vs j))

private theorem unchanged : Built fields src i [] b b := by
  exact ⟨by simp, rfl,by simp [offset,add_none]⟩

private theorem prepend (h : Built fields src (i+1) vs (put fields src b i v) out) :
    Built fields src i (v::vs) b out := by
  refine ⟨by simpa [put] using h.values,?_,fun j => (h.stored j).trans (joined b i j)⟩
  rw [h.width]
  unfold put
  split <;> simp

theorem fold_cells (items : List String) {b : Row} (pos : b.values.size = i)
    (pass : items.foldlM (Row.append codes fields src site) b = .ok out) :
    ∃ vs, Values codes fields i items vs ∧ Built fields src i vs b out := by
  induction items generalizing i b with
  | nil => cases pass; exact ⟨[],.nil,unchanged⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at pass
    obtain ⟨_,first,last⟩ := bind_ok pass
    obtain ⟨v,valid,rfl⟩ := (append_iff b pos).mp first
    obtain ⟨vs,more,built⟩ := ih (i := i+1) (by simp [put,pos]) last
    exact ⟨v::vs,.next valid more,prepend built⟩

theorem Values.fold (h : Values codes fields i items vs) (b : Row) (pos : b.values.size = i) :
    ∃ out, items.foldlM (Row.append codes fields src site) b = .ok out ∧ Built fields src i vs b out := by
  induction h generalizing b with
  | nil => exact ⟨b,rfl,unchanged⟩
  | @next i _ v _ _ valid _ ih =>
    obtain ⟨out,ok,proof⟩ := ih (put fields src b i v) (by simp [put,pos])
    refine ⟨out,?_,prepend proof⟩
    rw [List.foldlM_cons,(append_iff (site := site) (src := src) b pos).mpr ⟨_,valid,rfl⟩]
    exact ok

theorem Built.column (h : Built fields src 0 vs b out) (width : b.tables.size = fields.size)
    (amount : vs.length = fields.size) (j : Nat) (index : j < fields.size) (numeric : fields[j]!.width.isSome) :
    out.tables[j]! = (b.tables[j]!).push (line src [vs[j]!]) := by
  have got := h.stored j
  have before : j < b.tables.size := width.symm ▸ index
  have after : j < out.tables.size := h.width.symm ▸ before
  have present : j < vs.length := amount.symm ▸ index
  cases col : fields[j]!.width with
  | none => rw [col] at numeric; contradiction
  | some w =>
    simp only [offset,Nat.zero_le,↓reduceIte,Nat.sub_zero,Array.getElem?_eq_getElem before,
      Array.getElem?_eq_getElem after,List.getElem?_eq_getElem present,Option.map,
      Option.some.injEq] at got
    change out.tables[j] = add src fields[j]! (some vs[j]) b.tables[j] at got
    unfold add at got
    rw [col] at got
    rw [getElem!_pos out.tables j after,getElem!_pos b.tables j before,getElem!_pos vs j present]
    exact got

end ViveProofs.CodeColumns
