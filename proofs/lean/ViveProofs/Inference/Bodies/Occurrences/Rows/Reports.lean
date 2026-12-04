-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Models
import ViveProofs.Inference.Bodies.Finalization.Result

/-! The possible source reports of each declaration are
    exactly the reports obtained by reading its inferred
    row in all models of the shared closure. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Surface.Rewrite (Paired)
open Headers (Schema specification)

structure Faithful (s : Schema) (work : Array Work) (q : Problem) (w : Work) (r : Inferred) : Prop where
  name : r.work = w
  choices : ∀ f, Possible s work w f ↔ ∃ σ, Model q.store σ ∧ emitted q r σ = f

theorem Models.faithful (worlds : Models s ws rs q) (adm : Declarations.Admissible s ws) : Paired (Faithful s ws q) ws rs := by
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
    exact ⟨σ,m,single adm h (Array.getElem_mem a) want one⟩
  · rintro ⟨σ,m,rfl⟩
    have exists_ := (worlds.available _).mpr ⟨σ,m,rfl⟩
    exact ⟨family q σ,exists_,((worlds.annotations σ m).2 i a b).2⟩

theorem reports (form : Checking.Plain (specification work env ts) work r) (run : Setup.Computes work env ext ts rows out) :
    Paired (Faithful (specification work env ts) work out) work rows :=
  (models form run).faithful (Checking.produced form run).evidence.valid

theorem Faithful.model (h : Faithful s ws q w row) (m : Model q.store σ) : Possible s ws w (emitted q row σ) :=
  (h.choices _).mpr ⟨σ,m,rfl⟩

end ViveProofs.Inference.Bodies.Occurrences.Rows
