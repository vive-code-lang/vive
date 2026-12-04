-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.World

/-! A conversion hints its destination type at its
    operand. A source candidate needs the hint at
    a position exactly when the admitted ground
    typings give that operand several possible types. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

open Elaboration.Defaults (Unassigned)

abbrev Advice := Var × Ty
abbrev Hint := Ty × Ty
abbrev Suggestions := List Advice
abbrev Hints := List Hint

def read (σ : Assignment) (d : Advice) : Hint := (σ d.1,d.2)

def hints (ds : Suggestions) (σ : Assignment) : Hints := ds.map (read σ)

def Alternatives (prior : Meaning) (ds : Suggestions) (xs : Hints) := ∃ σ, prior σ ∧ hints ds σ = xs

def Open (possible : Hints → Prop) (i : Nat) := ¬∃ ty, ∀ h, possible h → h[i]?.map Prod.fst = some ty

def Selects (possible : Hints → Prop) (hs : Hints) :=
  ∀ i input target, hs[i]? = some (input,target) → Open possible i → input = target

def Adopts (prior : Meaning) (ds : Suggestions) (σ : Assignment) :=
  ∀ x ∈ ds, Unassigned prior x.1 → σ x.1 = x.2

private theorem open_iff {ds : Suggestions} (hit : ds[i]? = some p) : Open (Alternatives prior ds) i ↔ Unassigned prior p.1 := by
  have val (σ) : (hints ds σ)[i]?.map Prod.fst = some (σ p.1) := by simp [hints,hit,read]
  unfold Open Unassigned
  apply not_congr
  apply exists_congr
  intro t
  constructor
  · intro h σ m
    exact Option.some.inj ((val σ).symm.trans (h _ ⟨σ,m,rfl⟩))
  · rintro h _ ⟨σ,m,rfl⟩
    rw [val,h σ m]

theorem selects_iff (prior : Meaning) (ds : Suggestions) (σ) :
    Selects (Alternatives prior ds) (hints ds σ) ↔ Adopts prior ds σ := by
  constructor
  · intro yes d mem unk
    obtain ⟨i,found⟩ := List.getElem?_of_mem mem
    exact yes i _ _ (by simp [hints,read,found]) ((open_iff found).mpr unk)
  · intro yes i src ty some_ unk
    rw [hints,List.getElem?_map] at some_
    obtain ⟨d,pos,eq⟩ := Option.map_eq_some.mp some_
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact yes d (List.mem_of_getElem? pos) ((open_iff pos).mp unk)

theorem hints_append (a b σ) : hints (a ++ b) σ = hints a σ ++ hints b σ := List.map_append ..

def Scoped (n : Nat) (hs : Suggestions) := ∀ h ∈ hs, h.1 < n

theorem Scoped.agree (h : Scoped n xs) (eq : AgreesOn n σ τ) : hints xs τ = hints xs σ :=
  List.map_congr_left fun a mem => by simp [read,eq _ (h a mem)]

theorem Scoped.grow (h : Scoped n xs) (size : n ≤ m) : Scoped m xs := fun a mem => Nat.lt_of_lt_of_le (h a mem) size

end ViveProofs.Inference.Bodies.Conversions
