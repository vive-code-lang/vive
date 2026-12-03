-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Clause

/-! Invariants of the collected schema. State names and live layouts
    are each distinct. Every exposed field exists with word storage. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame)
open Header (Name)

def States (f : Frame) := ∀ n ns, (n,ns) ∈ f.states → Name n ∧ n ≠ "empty" ∧ Members f ns

structure Proper (f : Frame) : Prop where
  name : Name f.name
  inhabited : f.fields ≠ []
  distinct : (names f).Nodup
  fields : ∀ t ∈ f.fields, Name t.name
  exposed : Members f f.exposed
  word : Words f f.exposed
  unique : (f.states.map Prod.fst).Nodup
  states : States f
  active : ∀ n ns, (n,ns) ∈ f.states → Representable f ns

theorem Start.proper (h : Start origin name tokens f) : Proper f := by
  have ids := h.identifiers
  obtain ⟨fields,valid,full,distinct,ok,rfl⟩ := h
  refine ⟨ok,full,distinct,ids,?_,?_,?_,?_,?_⟩ <;> simp [Members,Words,States]

theorem Clause.proper (ok : Proper f) (h : Clause f ws g) : Proper g := by
  cases h with
  | expose raw words =>
    exact ⟨ok.name,ok.inhabited,ok.distinct,ok.fields,raw,words,ok.unique,ok.states,ok.active⟩
  | state name_ raw live fresh =>
    refine ⟨ok.name,ok.inhabited,ok.distinct,ok.fields,ok.exposed,ok.word,?_,?_,?_⟩
    · simp only [List.map_cons,List.nodup_cons,List.mem_map]
      exact ⟨fun ⟨s,mem,eq⟩ => fresh.2 s mem eq,ok.unique⟩
    · intro n ns member
      rcases List.mem_cons.mp member with eq | state
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨name_,fresh.1,raw⟩
      · exact ok.states _ _ state
    · intro n ns member
      rcases List.mem_cons.mp member with eq | prior
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact live
      · exact ok.active _ _ prior

theorem projected {xs : List α} {view : α → β} (distinct : (xs.map view).Nodup)
    (a : x ∈ xs) (b : y ∈ xs) (same : view x = view y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    simp only [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp a with rfl | left <;> rcases List.mem_cons.mp b with rfl | right
    · rfl
    · exact False.elim (distinct.1 (List.mem_map.mpr ⟨_,right,same.symm⟩))
    · exact False.elim (distinct.1 (List.mem_map.mpr ⟨_,left,same⟩))
    · exact ih distinct.2 left right

theorem Proper.exposure (ok : Proper f) (field_ : field ∈ f.fields) (seen : field.name ∈ f.exposed) :
    field.kind = .word := by
  obtain ⟨s,mem,eq,word⟩ := ok.word _ seen
  rwa [projected ok.distinct mem field_ eq] at word

def Distinct (f : Frame) := (f.states.map fun s => f.layout s.2).Nodup

structure Ready (f : Frame) : Prop extends Proper f where
  layouts : Distinct f

theorem Ready.separate (ok : Ready f) (a : (s,ls) ∈ f.states) (b : (t,rs) ∈ f.states) (ne : s ≠ t) :
    ∃ x ∈ names f, ¬(x ∈ ls ↔ x ∈ rs) := by
  have different : f.layout ls ≠ f.layout rs :=
    fun same => ne (congrArg Prod.fst (projected ok.layouts a b same))
  apply Classical.byContradiction
  intro no
  apply different
  apply (f.layout_eq_iff ..).mpr
  intro x mem
  apply Classical.byContradiction
  intro mismatch
  exact no ⟨x,mem,mismatch⟩

end ViveProofs.CoreSyntax.Schemas

