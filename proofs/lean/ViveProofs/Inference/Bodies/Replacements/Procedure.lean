-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Formals

/-! Revisiting a declaration under its original lexical
    frame establishes its entire typing rule. The rule
    for the current position then holds in every model of
    this procedure's deferred edges. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Snapshot)
open Discovery (language width)

structure Visited (allowed : Token → Prop) (q z : Snapshot old) (σ : Assignment) (rule : Assignment → Prop) : Prop where
  progress : Progress allowed q z
  extend : ∃ τ, Extension q z σ τ
  reflect : ∀ τ, Active z τ → rule τ

theorem Visited.congr (h : Visited allowed q z σ rule) (f : ∀ τ, rule τ → goal τ) :
    Visited allowed q z σ goal := ⟨h.progress,h.extend,fun τ a => f τ (h.reflect τ a)⟩

theorem procedure {q : Snapshot old} (r : Row allowed (language q) w xs f)
    (h : Input allowed q) (m : Satisfied q σ) (blank : q.locals = {}) (typed : requirement (language q) w σ) :
    Visited allowed q (PrivateInputs.scan xs f.result (entered f q)).2 σ (requirement (language q) w) := by
  obtain ⟨v,ps,out,ds,p⟩ := r.requirement.mp typed
  have bound := h.headers _ _ r.lookup
  obtain ⟨pr,sat,names⟩ := prepared_params h blank bound m
  let c := Group.config q.types none w (σ f.result)
  have initial : Entry allowed (entered f q) σ v c f.result :=
    ⟨⟨pr.input,sat,ps.placed pr.language names⟩,pr.env.symm,pr.extended bound.1,rfl⟩
  have tr := r.block initial p
  obtain ⟨τ,ext,_⟩ := tr.build
  refine ⟨pr.then tr.progress,⟨τ,ext.satisfies,fun i b => ext.agreement i (pr.extended b)⟩,?_⟩
  intro υ fit
  obtain ⟨use,b⟩ := tr.reflect υ fit
  exact r.requirement.mpr ⟨_,ps.rebind pr.language names υ,_,use,b⟩

def indexed (lang : Discovery.Language) (ws : Array Work) (i : Nat) (σ : Assignment) :=
  ∀ h : i < ws.size, requirement lang ws[i] σ

def visit (ws : Array Work) (i : Nat) (q : Snapshot old) := (PrivateInputs.visit (Headers.declarations ws) i q).2

private theorem default_none (l : Discovery.Language) : Discovery.participant l (default : Decl) = none := rfl

theorem inspected {q : Snapshot old} (catalog : Catalog allowed (language q) ws)
    (h : Input allowed q) (m : Satisfied q σ) (blank : q.locals = {}) (typed : joint (language q) ws σ) (i : Nat) :
    Visited allowed q (visit ws i q) σ (indexed (language q) ws i) := by
  unfold visit
  rw [Discovery.visit_cases]
  by_cases seen : i < ws.size
  · have pos : i < (Headers.declarations ws).size := by simp [Headers.declarations,seen]
    have hit := Array.getElem_mem seen
    obtain ⟨xs,f,row⟩ := catalog _ hit
    have eq : (Headers.declarations ws)[i] = ws[i].decl := by simp [Headers.declarations]
    rw [getElem!_pos _ i pos,eq,row.participant]
    exact (procedure row h m blank (typed _ hit)).congr (fun _ a _ => a)
  · have neg : ¬ i < (Headers.declarations ws).size := by simp [Headers.declarations,seen]
    rw [getElem!_neg _ i neg,default_none]
    exact ⟨.refl h,⟨σ,.refl m⟩,fun _ _ a => (seen a).elim⟩

end ViveProofs.Inference.Bodies.Replacements
