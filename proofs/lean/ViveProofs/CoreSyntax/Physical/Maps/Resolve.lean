-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Grid

/-! An operand uses its parameter binding when present. An
    unbound operand must spell its concrete byte layout. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (ByteLayout)
open Vive.Core.LayoutFamily (Choice resolve)
open Header (Name)

def key (token : String) := (token.splitOn ":").headD token

def Found (xs : Choice) (p : String) (layout : Layout) :=
  ∃ left right, xs = left ++ (p,layout)::right ∧ ∀ other ∈ left, p ≠ other.1

theorem found_iff (xs : Choice) : xs.lookup p = some v ↔ Found xs p v := by
  simp only [List.lookup_eq_some_iff,bne_iff_ne,Found]

def Uses (xs : Choice) (token : String) (layout : ByteLayout) :=
  (∃ tag, Found xs (key token) (tag,layout)) ∨ (key token ∉ xs.map Prod.fst ∧ token = layout.spelling)

theorem resolve_iff : resolve xs token = .ok l ↔ Uses xs token l := by
  unfold resolve
  rw [← key]
  constructor
  · cases e : xs.lookup (key token) with
    | none => exact fun h => .inr ⟨(absent _).mp e,Bytes.layout_iff.mp h⟩
    | some v =>
      obtain ⟨s,w⟩ := v
      intro h; cases h
      exact .inl ⟨s,(found_iff _).mp e⟩
  · rintro (⟨tag,val⟩ | ⟨no,sp⟩)
    · rw [(found_iff _).mpr val]; rfl
    · rw [(absent _).mpr no]
      exact Bytes.layout_iff.mpr sp

theorem Uses.name (h : Uses xs token layout) (names : Named xs) (plain : Plain token) : Name token := by
  rcases h with ⟨_,l,tail,e,_⟩ | ⟨_,rfl⟩
  · have one : key token = token := by simp [key,plain.spelling]
    rw [one] at e
    subst xs
    exact (names _ (List.mem_append_right l (.head _))).1
  · exact spelling layout

inductive Operand : String → Prop
  | raw (n : Name name) : Operand name
  | qualified (p : Name param) (k : Name domain) : Operand (joined param domain)

theorem Params.operand (h : Params sets seen words ps) (names : Domains sets) (inc : token ∈ words)
    (uses : Uses xs token layout) (choice : xs ∈ grid ps) : Operand token := by
  rcases h.spelling inc with plain | ⟨p,m,rfl⟩
  · exact .raw (uses.name (h.named names choice) plain)
  · obtain ⟨a,b⟩ := h.domain m
    exact .qualified a (names _ b).1

end ViveProofs.CoreSyntax.Physical.Maps
