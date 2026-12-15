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

def Pattern.origins (p : Pattern) := p.anchor :: p.raw.toList

private theorem located (sites env key t headers) : Located t (Frame.RowBinding.locate sites env key t headers) := by
  unfold Frame.RowBinding.locate
  dsimp only [Option.elim]
  repeat' first
    | split
    | exact .refl
    | refine ⟨rfl,?_,Nat.le_refl _,?_⟩
      · first | rfl | cases h : t.part <;> simp [Token.atCell,Site.ordinal,h,Id.run]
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
      cases part : t.part <;> simp [Token.atCell,Site.ordinal,part,Id.run]

private theorem joined (ts : Array Token) (i j : Nat) :
    Located ts[i]! {ts[i]! with role := Frame.Template.joinedRole ts i j} := by
  unfold Frame.Template.joinedRole
  dsimp only
  repeat' first | split | exact .refl | exact ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩

private theorem composed (env t parts lex) : (Frame.RowBinding.composed env t parts lex).constructorName = none := by
  have fresh (pending : Frame.LocalMarks) (text : String) :
      ({t with text,role := if pending.isEmpty then .ordinary else .composed pending.reverse}).constructorName = none := by
    split <;> rfl
  exact fresh _ _

private theorem aliased (aliases written t) : Located t (Frame.RowBinding.localToken aliases written t) := by
  have fresh (pending : Frame.LocalMarks) (text : String) :
      Located t {t with text,role := if pending.isEmpty then .ordinary else .composed pending.reverse} := by
    split <;> exact ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩
  have keep (parts read) : Located t (Frame.RowBinding.compose t parts id read) := fresh _ _
  unfold Frame.RowBinding.localToken
  split
  · split
    · exact .refl
    · split
      · exact ⟨rfl,rfl,Nat.le_refl _,.inl rfl⟩
      · split
        · exact ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩
        · exact .refl
  · split
    · split
      · exact ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩
      · exact .refl
    · have branch {yes no : Token} (b : Bool) (ht : Located t yes) (hf : Located t no) :
          Located t (if b then yes else no) := by split <;> assumption
      apply branch
      · exact .refl
      · apply branch
        · exact keep _ _
        · dsimp only
          split
          · exact keep _ _
          · exact ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩

private theorem renamed (lex) (pending : Frame.RowBinding.PendingNames) (t) :
    Located t (Frame.RowBinding.rename lex pending t) := by
  induction pending generalizing t with
  | nil => exact .refl
  | cons pair rest ih =>
    obtain ⟨header,aliases⟩ := pair
    unfold Frame.RowBinding.rename
    rw [List.foldl_cons]
    dsimp only
    split
    · exact ih t
    · exact (aliased ..).trans (ih _)

private theorem chosen (env ts lex t) : Located t (Template.renamed env ts lex t) := by
  dsimp only [Template.renamed]
  split
  · exact .refl
  · exact renamed ..

theorem Pattern.template (p : Pattern) (row : Array String × Nat) :
    Traced p.origins (p.bind row).2.template.toList := by
  change Traced p.origins (Frame.RowBinding.prepared (Frame.RowBinding.columns p.parent p.selection row).1
    (Frame.RowBinding.dedent (Frame.rowTemplate p.raw) p.shift) p.lexical).toList
  rw [Template.prepared_eq,Array.toList_map,Template.dedent_eq]
  intro t hit
  obtain ⟨before,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨k,ok,rfl⟩ := List.mem_mapIdx.mp mem
  obtain ⟨i,j,_,e⟩ := (Template.source p.raw).member (List.getElem_mem ok)
  have live := Nat.lt_of_lt_of_le e.bounds.1 e.bounds.2
  have hit : p.raw[i]! ∈ p.raw.toList := by
    rw [getElem!_pos p.raw i live,Array.mem_toList_iff]
    exact Array.getElem_mem live
  refine ⟨_,List.mem_cons_of_mem _ hit,?_⟩
  rw [e.origin]
  refine (joined p.raw i j).trans (Located.trans ?_ (chosen ..))
  exact ⟨rfl,rfl,Nat.sub_le _ _,.inl rfl⟩

private theorem copy (src sites env tokens i t) : Located t (Template.resolvedCopy src sites env tokens i t) := by
  unfold Template.resolvedCopy
  split
  · exact ⟨rfl,rfl,Nat.le_refl _,.inl rfl⟩
  apply resolved
  unfold Template.locatedCopy
  split
  · exact ⟨rfl,rfl,Nat.le_refl _,.inl rfl⟩
  refine selected _ _ _ _ ⟨rfl,rfl,Nat.le_refl _,.inl rfl⟩ ?_
  unfold Template.copy
  dsimp only
  repeat' first | split | exact ⟨rfl,rfl,Nat.le_refl _,.inl rfl⟩ | exact ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩
  exact ⟨rfl,rfl,Nat.le_refl _,.inr (composed ..)⟩

theorem Pattern.Binds.traced (h : Pattern.Binds p row made) : Traced p.origins made.toList := by
  intro t mem
  obtain ⟨i,j,_,pos,last,_,_,rfl⟩ := Template.Substituted.origin h mem
  have live : i < p.raw.size := Nat.lt_of_lt_of_le pos last
  have raw : p.raw[i]! ∈ p.raw.toList := by
    rw [getElem!_pos p.raw i live,Array.mem_toList_iff]
    exact Array.getElem_mem live
  refine ⟨_,List.mem_cons_of_mem _ raw,(joined p.raw i j).trans ?_⟩
  refine Located.trans ?_ (copy ..)
  refine Located.trans ?_ (chosen ..)
  exact ⟨rfl,rfl,Nat.sub_le _ _,.inl rfl⟩

theorem earlier {ts : Array Token} (live : i+1 < ts.size) : ts[i]! ∈ ts.toList.dropLast := by
  have pos : i < ts.pop.size := by simp; omega
  have mem := Array.getElem_mem (xs:=ts.pop) pos
  rw [←Array.toList_pop,Array.mem_toList_iff,getElem!_pos _ _ (by omega)]
  simpa [Array.getElem_pop] using mem

theorem slice {ts : Array Token} (h : first < last → last < ts.size) :
    Traced ts.toList.dropLast (ts.extract first last).toList := by
  intro t mem
  obtain ⟨j,inside,eq⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp mem)
  rw [Array.getElem_extract] at eq
  rw [Array.size_extract] at inside
  have live : first + j + 1 < ts.size := by have := h (by omega); omega
  have present := earlier live
  rw [getElem!_pos _ _ (by omega),eq] at present
  exact ⟨t,present,.refl⟩

/-- The supplied tokens and the pending operands both originate in
    this source. The final token closes the current stream. -/
structure Sourced (roots : List Token) (pending : Outer) (ts : Array Token) : Prop where
  written : Traced roots ts.toList.dropLast
  template : ∀ c, pending = some c → c.template.size+1 = ts.size ∧ Traced roots c.template.toList

theorem Sourced.part (src : Sourced roots pending ts) (bound : first < last → last < ts.size) :
    let source := ts.extract first last
    Traced roots ((pending.map (·.inside i)).elim source fun c => c.body first source names origins).toList := by
  intro chunk
  have part := src.written.trans (slice bound)
  cases pending with
  | none => exact part
  | some c =>
    change Traced roots ((c.inside i).body first chunk names origins).toList
    obtain ⟨size,prior⟩ := src.template c rfl
    simp (config := { zeta := false }) only [Frame.RowBinding.Context.body,indexed_copy]
    dsimp only
    rw [Array.toList_mapIdx]
    intro t mem
    obtain ⟨j,inside,rfl⟩ := List.mem_mapIdx.mp mem
    have idx : first+j < c.template.size := by
      simp only [chunk,Array.length_toList,Array.size_extract] at inside
      have stop := bound (by omega)
      omega
    have authored : Origin roots ((c.inside i).template[first+j]!) := by
      change Origin roots c.template[first+j]!
      rw [getElem!_pos c.template (first+j) idx]
      exact prior _ (Array.mem_toList_iff.mpr (Array.getElem_mem idx))
    split
    · obtain ⟨_,mem,seen⟩ := authored
      exact ⟨_,mem,seen.trans ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩⟩
    · split
      · exact part _ (List.getElem_mem inside)
      · exact authored

theorem dedent_size (ts : Array Token) (n : Nat) : (Frame.RowBinding.dedent ts n).size = ts.size := by
  simpa using congrArg List.length (Template.dedent_eq ts n)

theorem dedent_sites (ts : Array Token) (n : Nat) : Traced ts.toList (Frame.RowBinding.dedent ts n).toList := by
  rw [Template.dedent_eq]
  intro t mem
  obtain ⟨k,ok,rfl⟩ := List.mem_mapIdx.mp mem
  exact ⟨_,List.getElem_mem ok,rfl,rfl,Nat.sub_le _ _,.inl rfl⟩

theorem prepared (bind : Pattern.Binds p row made) :
    Sourced p.origins (some (p.bind row).2) (made.push p.marker) := by
  refine ⟨by simpa using bind.traced,?_⟩
  intro c eq
  cases Option.some.inj eq
  refine ⟨?_,p.template row⟩
  change (Frame.RowBinding.prepared (Frame.RowBinding.columns p.parent p.selection row).1
    (Frame.RowBinding.dedent (Frame.rowTemplate p.raw) p.shift) p.lexical).size+1 = (made.push p.marker).size
  rw [Template.prepared_size,Array.size_push,dedent_size,Template.Substituted.size bind]

end ViveProofs.Parser.Layout.Static
