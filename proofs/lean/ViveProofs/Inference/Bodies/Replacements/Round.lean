-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Procedure
import ViveProofs.Inference.Bodies.Replacements.Reset
import ViveProofs.Inference.Bodies.Replacements.Saturate

/-! A body is either scheduled for inspection or justified
    in every model supported by its current deferred pairs.
    Resetting and rescanning the current position reestablishes
    that property in a monotone extension of the type forest. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Data Agenda advance finishScan)
open Discovery (width language Language fits)
open Headers (declarations)

def Covered (plan : Conversions.Heads) (lang : Language) (ws : Array Work) (q : Data) (todo : List Nat) :=
  ∀ i, i ∉ todo → ∀ τ, Supported q i τ → indexed plan lang ws i τ

theorem Covered.all (h : Covered plan lang ws q []) (sup : Satisfied q τ) : joint plan lang ws τ := by
  intro w hit
  obtain ⟨i,idx,rfl⟩ := Array.getElem_of_mem hit
  exact h i (by simp) τ (sup.supports i) idx

structure Running (plan : Conversions.Heads) (lang : Language) (ws : Array Work) (q : Data) (w : Agenda) (σ : Assignment) : Prop where
  input : Input plan q
  language : Discovery.language q = lang
  model : Satisfied q σ
  typed : joint plan lang ws σ
  covered : Covered plan lang ws q w.todo
  saturated : w.todo = [] → Saturated q

structure Arrival (q z : Data) (σ τ : Assignment) : Prop where
  size : width q ≤ width z
  keeps : ∀ υ, fits z υ → fits q υ
  extension : Extension q z σ τ

theorem Arrival.refl (m : Satisfied q σ) : Arrival q q σ σ := ⟨Nat.le_refl _,fun _ s => s,.refl m⟩

theorem Arrival.then (a : Arrival q z σ τ) (b : Arrival z v τ υ) : Arrival q v σ υ :=
  ⟨Nat.le_trans a.size b.size,fun x m => a.keeps x (b.keeps x m),a.extension.then a.size b.extension⟩

theorem step {ws : Array Work} (catalog : Catalog plan lang ws) (h : Running plan lang ws q w σ)
    (next : w.todo = i :: rest) :
    let z := advance (declarations ws) q w i rest next
    ∃ τ, Arrival q z σ τ ∧ Running plan lang ws z z.pending.queue τ := by
  let start := Discovery.Watching.start q w i rest next
  have act : language start = lang := h.language
  have p : Visited plan start (visit ws i start) σ (indexed plan lang ws i) := by
    rw [←act]
    exact inspected (act.symm ▸ catalog) (h.input.clear_ i) (h.model.clear i) rfl (act.symm ▸ h.typed) i
  let r := visit ws i start
  let z := finishScan r
  obtain ⟨τ,m⟩ := p.extend
  have last := batch p.progress.input m.satisfies
  have move := p.progress.then last.progress
  have hs : Discovery.Headers (width q) lang := h.language ▸ h.input.headers
  have typed : joint plan lang ws τ := (joint_stable hs σ τ m.agreement).symm ▸ h.typed
  change ∃ τ, Arrival q z σ τ ∧ Running plan lang ws z z.pending.queue τ
  refine ⟨τ,⟨move.size,?_,last.satisfies,m.agreement⟩,
    move.input,move.language.trans act,last.satisfies,typed,?_,complete_round p.progress.input m.satisfies⟩
  · exact move.keeps
  · intro j done υ sup
    by_cases eq : i = j
    · subst j
      have cur : current r = i := p.progress.current
      have supported : Active r υ := by unfold Active; rw [cur]; exact last.progress.supports i υ sup
      exact p.reflect υ supported
    · have previous : j ∉ w.todo := by
        rw [next,List.mem_cons,not_or]
        exact ⟨Ne.symm eq,fun k => done (move.todo k)⟩
      exact h.covered j previous υ ((move.supports j υ sup).cleared eq)

end ViveProofs.Inference.Bodies.Replacements
