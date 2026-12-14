-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Rules

/-! Origin and column correspondence for tokens in a bound static row. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface

structure Located (authored generated : Token) : Prop where
  line : generated.line = authored.line
  ordinal : generated.ordinal = authored.ordinal
  column : generated.column ≤ authored.column
  constructor : generated.constructorName = authored.constructorName ∨ generated.constructorName = none

theorem Located.refl : Located t t := ⟨rfl,rfl,Nat.le_refl _,.inl rfl⟩

theorem Located.trans (a : Located u v) (b : Located v w) : Located u w := by
  refine ⟨b.line.trans a.line,b.ordinal.trans a.ordinal,Nat.le_trans b.column a.column,?_⟩
  rcases b.constructor with copied | fresh
  · rw [copied]; exact a.constructor
  · exact .inr fresh

def Origin (source : List Token) (t : Token) := ∃ s ∈ source, Located s t
def Traced (source emitted : List Token) := ∀ t ∈ emitted, Origin source t

theorem Traced.refl : Traced xs xs := fun t h => ⟨t,h,.refl⟩

theorem Traced.trans (first : Traced xs ys) (last : Traced ys zs) : Traced xs zs := by
  intro t mem
  obtain ⟨mid,hit,orig⟩ := last t mem
  obtain ⟨raw,in_,located⟩ := first mid hit
  exact ⟨raw,in_,located.trans orig⟩

theorem Traced.append (a : Traced ts xs) (b : Traced ts ys) : Traced ts (xs++ys) := by
  intro t mem
  rcases List.mem_append.mp mem with h | h
  · exact a t h
  · exact b t h

theorem Traced.cons (h : Origin ts t) (tail : Traced ts xs) : Traced ts (t :: xs) :=
  List.forall_mem_cons.mpr ⟨h,tail⟩

theorem Traced.finish {ts out : Array Token} (nonempty : 0 < ts.size) (prior : Traced ts.toList out.toList) :
    Traced ts.toList (out.push ts.back!).toList ∧ (out.push ts.back!).back? = ts.back? := by
  have last : ts.size-1 < ts.size := by omega
  have mem : ts[ts.size-1] ∈ ts.toList := Array.mem_toList_iff.mpr (Array.getElem_mem last)
  have keep : Origin ts.toList ts[ts.size-1] := ⟨_,mem,.refl⟩
  simp only [Array.push_toList,Array.back?_push,Array.back!,getElem!_pos ts (ts.size-1) last]
  exact ⟨prior.append (by simpa [Traced] using keep),by simp [Array.back?,last]⟩

def Pattern.origins (p : Pattern) := p.anchor :: p.source.toList

private theorem located (sites env key t) : Located t (Frame.RowBinding.locate sites env key t) := by
  unfold Frame.RowBinding.locate
  dsimp only [Option.elim]
  repeat' first
    | split
    | exact .refl
    | refine ⟨rfl,?_,Nat.le_refl _,?_⟩
      · first | rfl | cases h : t.part <;> simp [Frame.RowBinding.atCell,Site.ordinal,h,Id.run]
      · first | exact .inl rfl | exact .inr rfl

private theorem selected (sites env ts i) (src : Located a key) (val : Located a t) :
    Located a (Frame.RowBinding.selected sources sites env ts i key t) := by
  have clear : Located t {t with role := .ordinary} := ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩
  unfold Frame.RowBinding.selected
  dsimp only
  repeat' first
    | split
    | exact val.trans (located ..)
    | exact (val.trans clear).trans (located ..)
    | exact src.trans ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩

private theorem resolved (env ts i) (h : Located a t) :
    Located a (Frame.RowBinding.resolveCell env ts i t) := by
  unfold Frame.RowBinding.resolveCell
  dsimp only
  repeat' first
    | split
    | exact h
    | refine h.trans ⟨rfl,?_,Nat.le_refl _,.inr rfl⟩
      cases part : t.part <;> simp [Frame.RowBinding.atCell,Site.ordinal,part,Id.run]

private theorem composed (env t parts) : (Frame.RowBinding.composed env t parts).constructorName = none := by
  have fresh (pending : Frame.LocalMarks) (text : String) :
      ({t with text,role := if pending.isEmpty then .ordinary else .composed pending.reverse}).constructorName = none := by
    split <;> rfl
  exact fresh _ _

theorem Pattern.Binds.traced (h : Pattern.Binds p row made) : Traced p.origins made.toList := by
  intro t mem
  obtain ⟨i,j,_,pos,last,_,_,rfl⟩ := Template.Instantiated.origin h mem
  have live : i < p.source.size := Nat.lt_of_lt_of_le pos last
  have raw : p.source[i]! ∈ p.source.toList := by
    rw [getElem!_pos p.source i live,Array.mem_toList_iff]
    exact Array.getElem_mem live
  refine ⟨_,List.mem_cons_of_mem _ raw,?_⟩
  unfold Template.resolvedCopy
  split
  · exact ⟨rfl,rfl,Nat.sub_le _ _,.inl rfl⟩
  apply resolved
  unfold Template.locatedCopy
  split
  · exact ⟨rfl,rfl,Nat.sub_le _ _,.inl rfl⟩
  refine selected _ _ _ _ ⟨rfl,rfl,Nat.sub_le _ _,.inl rfl⟩ ?_
  unfold Template.copy
  dsimp only
  repeat' first | split | exact ⟨rfl,rfl,Nat.sub_le _ _,.inl rfl⟩ | exact ⟨rfl,rfl,Nat.sub_le _ _,.inr rfl⟩
  exact ⟨rfl,rfl,Nat.sub_le _ _,.inr (composed ..)⟩

end ViveProofs.Parser.Layout.Static
