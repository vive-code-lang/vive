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

theorem cell_ordinal (t : Token) (site : Site) :
    (t.atCell site).ordinal = t.ordinal := by
  cases h : t.part with
  | assembled file line i =>
    by_cases empty : i = 0 <;> cases hs : site.part <;> simp [Token.atCell,Site.ordinal,h,hs,empty]
  | _ => cases hs : site.part <;> simp [Token.atCell,Site.ordinal,h,hs]

private theorem located (sites env key t headers) : Located t (Frame.RowBinding.locate sites env key t headers) := by
  unfold Frame.RowBinding.locate
  dsimp only [Option.elim]
  repeat' first
    | split
    | exact .refl
    | refine ⟨rfl,?_,Nat.le_refl _,?_⟩
      · first | rfl | exact cell_ordinal t _
      · first | exact .inl rfl | exact .inr rfl

private theorem selected (sites env ts i) (val : Located a t) :
    Located a (Frame.RowBinding.selected sources sites env ts i key t) := by
  have clear : Located t {t with role := .ordinary} := ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩
  have mark (x : Token) (who : Option (String × Nat)) :
      Located x {x with part := who.elim x.part fun site => SourcePart.assembled site.1 site.2 x.ordinal} := by
    cases who <;> exact ⟨rfl,rfl,Nat.le_refl _,.inl rfl⟩
  let chosen := Frame.RowBinding.locate sites env key t sources
  have marked (who : Option (String × Nat)) :
      Located a {chosen with part := who.elim chosen.part fun site => SourcePart.assembled site.1 site.2 chosen.ordinal} :=
    (val.trans (located sites env key t sources)).trans (mark chosen who)
  unfold Frame.RowBinding.selected
  dsimp only
  repeat' first
    | exact (val.trans clear).trans (located ..)
    | exact marked _
    | split

private theorem resolved (ts i) (h : Located a t) :
    Located a (Frame.RowBinding.resolveCell ts i t) := by
  unfold Frame.RowBinding.resolveCell
  repeat' first
    | exact h
    | exact h.trans ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩
    | split

private theorem joined (ts : Array Token) (i j : Nat) :
    Located ts[i]! {ts[i]! with role := Frame.Template.joinedRole ts i j} := by
  unfold Frame.Template.joinedRole
  dsimp only
  repeat' first | split | exact .refl | exact ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩

private theorem composed (env t parts lex) : Located t (Frame.RowBinding.composed env t parts lex) := by
  have fresh (pending : Frame.LocalMarks) (text : String) :
      Located t {t with text,role := if pending.isEmpty then .ordinary else .composed pending.reverse} := by
    split <;> exact ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩
  exact fresh _ _

theorem Pattern.template (p : Pattern) (row : Array String × Nat) :
    Traced p.origins (p.bind row).2.template.toList := by
  change Traced p.origins (Frame.RowBinding.dedent (Frame.rowTemplate p.raw) p.shift).toList
  rw [Template.dedent_eq]
  intro t hit
  obtain ⟨k,ok,rfl⟩ := List.mem_mapIdx.mp hit
  obtain ⟨i,j,_,e⟩ := (Template.source p.raw).member (List.getElem_mem ok)
  have live := Nat.lt_of_lt_of_le e.bounds.1 e.bounds.2
  have hit : p.raw[i]! ∈ p.raw.toList := by
    rw [getElem!_pos p.raw i live,Array.mem_toList_iff]
    exact Array.getElem_mem live
  refine ⟨_,List.mem_cons_of_mem _ hit,?_⟩
  rw [e.origin]
  apply (joined p.raw i j).trans
  exact ⟨rfl,rfl,Nat.sub_le _ _,.inl rfl⟩

private theorem copy (src sites env tokens i t) : Located t (Template.resolvedCopy src sites env tokens i t) := by
  unfold Template.resolvedCopy
  dsimp only
  split
  · exact ⟨rfl,rfl,Nat.le_refl _,.inl rfl⟩
  have emit (v : Token) (seen : Located t v) :
      Located t (src.emit (Template.envAt src env tokens i) t v) :=
    seen.trans ⟨rfl,rfl,Nat.le_refl _,.inl rfl⟩
  apply emit
  apply resolved
  unfold Template.locatedCopy
  split
  · exact ⟨rfl,rfl,Nat.le_refl _,.inl rfl⟩
  apply selected
  unfold Template.copy
  dsimp only
  repeat' first | split | exact ⟨rfl,rfl,Nat.le_refl _,.inl rfl⟩ | exact ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩
  exact composed ..

theorem Pattern.Binds.traced (h : Pattern.Binds p row made) : Traced p.origins made.toList := by
  intro t mem
  obtain ⟨i,j,_,pos,last,_,_,rfl⟩ := Template.Substituted.origin h mem
  have live : i < p.raw.size := Nat.lt_of_lt_of_le pos last
  have raw : p.raw[i]! ∈ p.raw.toList := by
    rw [getElem!_pos p.raw i live,Array.mem_toList_iff]
    exact Array.getElem_mem live
  refine ⟨_,List.mem_cons_of_mem _ raw,(joined p.raw i j).trans ?_⟩
  refine Located.trans ?_ (copy ..)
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

open Frame.RowBinding (WorkerEdits)

private theorem role_site (edits : WorkerEdits) (i) (t) : Located t (edits.word i t) := by
  unfold WorkerEdits.word
  split
  · exact ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩
  · exact .refl

private theorem edited (src : Sourced roots pending ts) (edits : WorkerEdits) :
    Sourced roots (edits.apply pending ts).1 (edits.apply pending ts).2 := by
  unfold WorkerEdits.apply
  split
  · exact src
  · let order := edits.order (ts.size-1)
    have bound : Traced roots ((order.map fun i => edits.word i.val ts[i.val]!).push ts.back!).toList.dropLast := by
      simp [Array.toList_map]
      intro t h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨t,mem,loc⟩ := src.written _ (earlier (i:=i.val) (by have := i.isLt; omega))
      exact ⟨t,mem,loc.trans (role_site _ _ _)⟩
    refine ⟨bound,?_⟩
    intro c env
    obtain ⟨p,raw,rfl⟩ := Option.map_eq_some.mp env
    obtain ⟨len,prior⟩ := src.template p raw
    refine ⟨by simp,?_⟩
    simp only [Array.toList_map]
    intro t h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have live : i.val < p.template.size := by have := i.isLt; omega
    rw [getElem!_pos p.template i.val live]
    obtain ⟨t,mem,loc⟩ := prior _ (Array.mem_toList_iff.mpr (Array.getElem_mem live))
    exact ⟨t,mem,loc.trans (role_site _ _ _)⟩

theorem Sourced.rebind (src : Sourced roots pending ts) (codes : Frame.Family.Scope) :
    Sourced roots (Frame.RowBinding.rebind pending codes ts).1 (Frame.RowBinding.rebind pending codes ts).2 :=
  edited src _


open Frame.Logical.Static (boundInputs joinedHyphen)

theorem Sourced.issued (src : Sourced roots pending ts) (codes : Frame.Family.Scope) :
    Sourced roots (boundInputs pending codes ts).1 (boundInputs pending codes ts).2 := by
  have prior := src.rebind codes
  unfold boundInputs
  cases input : Frame.RowBinding.rebind pending codes ts with
  | mk p tokens =>
    simp only [input] at prior
    dsimp only
    split
    · rename_i marked
      refine ⟨?_,?_⟩
      · simp only [Array.push_toList,List.dropLast_concat,Array.toList_mapIdx,Array.toList_pop]
        intro t mem
        obtain ⟨i,hi,rfl⟩ := List.mem_mapIdx.mp mem
        obtain ⟨x,original,loc⟩ := prior.written _ (List.getElem_mem hi)
        refine ⟨x,original,loc.trans ?_⟩
        unfold Frame.Logical.Static.markedInput
        split
        · exact ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩
        · unfold joinedHyphen
          split
          · exact .refl
          · split <;> exact ⟨rfl,rfl,Nat.le_refl _,.inl rfl⟩
      · intro c e
        obtain ⟨size,sites⟩ := prior.template c e
        exact ⟨by simp; omega,sites⟩
    · exact prior

theorem Sourced.part (src : Sourced roots pending ts) (bound : first < last → last < ts.size) :
    let source := ts.extract first last
    Traced roots ((pending.map (·.inside i)).elim source fun c => c.body first source.size).toList := by
  intro chunk
  cases pending with
  | none => exact src.written.trans (slice bound)
  | some c =>
    change Traced roots ((c.inside i).body first chunk.size).toList
    obtain ⟨size,prior⟩ := src.template c rfl
    intro t mem
    simp only [Frame.RowBinding.Context.body,Array.toList_ofFn,List.mem_ofFn] at mem
    obtain ⟨j,rfl⟩ := mem
    have idx : first+j.val < c.template.size := by
      have inside := j.isLt
      simp only [chunk,Array.size_extract] at inside
      have stop := bound (by omega)
      omega
    change Origin roots c.template[first+j.val]!
    rw [getElem!_pos c.template (first+j.val) idx]
    exact prior _ (Array.mem_toList_iff.mpr (Array.getElem_mem idx))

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
  change (Frame.RowBinding.dedent (Frame.rowTemplate p.raw) p.shift).size + 1 = (made.push p.marker).size
  rw [Array.size_push,dedent_size,Template.Substituted.size bind]

end ViveProofs.Parser.Layout.Static
