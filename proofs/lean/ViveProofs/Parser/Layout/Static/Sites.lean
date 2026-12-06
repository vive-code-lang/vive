-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Blocks

/-! Static expansion preserves the authored line and ordinal of each
    source site and translates columns towards the enclosing scope.
    Synthetic braces originate at the family directive itself. -/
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

private theorem earlier {ts : Array Token} (live : i+1 < ts.size) : ts[i]! ∈ ts.toList.dropLast := by
  have pos : i < ts.pop.size := by simp; omega
  have mem := Array.getElem_mem (xs:=ts.pop) pos
  rw [←Array.toList_pop,Array.mem_toList_iff,getElem!_pos _ _ (by omega)]
  simpa [Array.getElem_pop] using mem

private theorem placed (live : i+1 < ts.size) : Origin ts.toList.dropLast (anchor ts i levels) :=
  ⟨_,earlier live,rfl,rfl,Nat.sub_le _ _,.inl rfl⟩

def Pattern.origins (p : Pattern) := p.anchor :: p.source.toList

private theorem parents (h : Selected codes path ts i (.family f) first body) :
    Traced ts.toList.dropLast (pattern ts i levels f first body).origins := by
  apply Traced.cons (placed h.live)
  intro t mem
  obtain ⟨j,inside,eq⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp mem)
  change j < (ts.extract first body.stop).size at inside
  change (ts.extract first body.stop)[j] = t at eq
  rw [Array.getElem_extract] at eq
  have bounds := h.bounds
  rw [Array.size_extract] at inside
  have live : first + j + 1 < ts.size := by omega
  have present := earlier live
  rw [getElem!_pos _ _ (by omega),eq] at present
  exact ⟨t,present,.refl⟩

private theorem bound (h : Pattern.Binds p row made) : Traced p.origins made.toList := by
  intro t mem
  obtain ⟨i,j,_,pos,last,_,_,rfl⟩ := Template.Instantiated.origin h mem
  have live : i < p.source.size := Nat.lt_of_lt_of_le pos last
  have raw : p.source[i]! ∈ p.source.toList := by
    rw [getElem!_pos p.source i live,Array.mem_toList_iff]
    exact Array.getElem_mem live
  exact ⟨_,List.mem_cons_of_mem _ raw,rfl,rfl,Nat.sub_le _ _,.inl rfl⟩

private theorem brace (p : Pattern) (text : String) : Origin p.origins (p.anchor.toSite.token text) :=
  ⟨_,.head _,rfl,rfl,Nat.le_refl _,.inr rfl⟩

private theorem enclosed (h : Pattern.Binds p row made)
    (nested : Traced (made.push p.marker).toList.dropLast body.toList.dropLast) :
    Traced p.origins (p.block body) := by
  have more : Traced p.origins body.toList.dropLast := (bound h).trans (by simpa using nested)
  have last (text : String) : Traced p.origins [p.anchor.toSite.token text] :=
    Traced.cons (brace p text) (by simp [Traced])
  unfold Pattern.block
  split
  · exact more.append (last "\n")
  · exact Traced.cons (brace p "{") (more.append (last "}"))

theorem Expansion.traced (h : Expansion codes path ts out) : Traced ts.toList.dropLast out.toList.dropLast := by
  refine @Expansion.rec codes path
    (fun ts out _ => Traced ts.toList.dropLast out.toList.dropLast)
    (fun ts _ _ xs _ => Traced ts.toList.dropLast xs.dropLast)
    (fun p _ xs _ => Traced p.origins xs) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ h
  · intros; exact Traced.refl
  · intros; assumption
  · intros; simp [Traced]
  · intro i ts levels xs live _ rest ih
    rw [List.dropLast_cons_of_ne_nil rest.nonempty]
    exact Traced.cons (placed live) ih
  · intros; assumption
  · intros; assumption
  · intro ts i f first area levels chunks xs sel _ tail copied after
    rw [List.dropLast_append_of_ne_nil tail.nonempty]
    exact ((parents sel).trans copied).append after
  · intros; simp [Traced]
  · intro body p rows xs row made bind _ _ inner more
    exact (enclosed bind inner).append more

private theorem splitEnd (xs : List Token) : xs.dropLast ++ xs.getLast?.toList = xs := by
  by_cases empty : xs = []
  · simp [empty]
  · rw [List.getLast?_eq_getLast empty]
    exact List.dropLast_concat_getLast empty

theorem Expansion.all (h : Expansion codes path ts out) : Traced ts.toList out.toList := by
  have last : out.toList.getLast? = ts.toList.getLast? := by simpa using h.terminal
  intro t mem
  rw [←splitEnd out.toList,last] at mem
  rcases List.mem_append.mp mem with earlier | end_
  · obtain ⟨u,hit,loc⟩ := h.traced t earlier
    rw [←splitEnd ts.toList]
    exact ⟨u,List.mem_append_left _ hit,loc⟩
  · rw [←splitEnd ts.toList]
    exact ⟨t,List.mem_append_right _ end_,.refl⟩

end ViveProofs.Parser.Layout.Static
