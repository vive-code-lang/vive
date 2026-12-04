-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Source
import ViveProofs.Inference.Bodies.Finalization.Result
import ViveProofs.Surface.Rewrite.Arrays

/-! A family of source worlds assigns possible reports
    to each procedure. Pairing its judgments with
    solver models gives every possible report at
    the corresponding row. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Surface.Rewrite (Paired)

def family (q : Problem) (σ : Assignment) := Group.initial (world q σ)

theorem family_eq (e : z.signatures = q.signatures) : family z = family q := by
  funext σ
  simp only [family,Group.initial,world,e]

structure Rules where
  env : TypeEnv
  types : World → Prop
  report : World → Work → Report → Prop

namespace Rules

def Possible (s : Rules) (w : Work) (r : Report) := ∃ v, s.types v ∧ s.report v w r

def Unique (s : Rules) (ws : Array Work) :=
  ∀ {v w x y}, s.types v → w ∈ ws → s.report v w x → s.report v w y → x = y

structure Models (s : Rules) (ws : Array Work) (rs : Array Inferred) (q : Problem) : Prop where
  env : q.env = s.env
  available : ∀ v, s.types v ↔ ∃ σ, Model q.store σ ∧ family q σ = v
  annotations : ∀ σ, Model q.store σ →
    Paired (fun w row => row.work = w ∧ s.report (family q σ) w (emitted q row σ)) ws rs

structure Faithful (s : Rules) (q : Problem) (w : Work) (r : Inferred) : Prop where
  name : r.work = w
  choices : ∀ f, Possible s w f ↔ ∃ σ, Model q.store σ ∧ emitted q r σ = f

theorem Models.faithful (worlds : Models s ws rs q) (unique_ : Unique s ws) : Paired (Faithful s q) ws rs := by
  obtain ⟨τ,sat⟩ := Finalization.inhabited q
  have init := worlds.annotations τ sat
  refine ⟨init.1,?_⟩
  intro i a b
  refine ⟨(init.2 i a b).1,?_⟩
  intro r
  constructor
  · rintro ⟨v,h,one⟩
    obtain ⟨σ,m,rfl⟩ := (worlds.available v).mp h
    have want := ((worlds.annotations σ m).2 i a b).2
    exact ⟨σ,m,unique_ h (Array.getElem_mem a) want one⟩
  · rintro ⟨σ,m,rfl⟩
    have exists_ := (worlds.available _).mpr ⟨σ,m,rfl⟩
    exact ⟨family q σ,exists_,((worlds.annotations σ m).2 i a b).2⟩

theorem Faithful.model (h : Faithful s q w row) (m : Model q.store σ) : Possible s w (emitted q row σ) :=
  (h.choices _).mpr ⟨σ,m,rfl⟩

end Rules

end ViveProofs.Inference.Bodies.Occurrences.Rows
