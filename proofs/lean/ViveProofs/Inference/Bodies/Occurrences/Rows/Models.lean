-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Sequence
import ViveProofs.Inference.Bodies.Occurrences.Rows.Possible
import ViveProofs.Inference.Bodies.Checking.Models

/-! The source worlds of a successful shared closure
    are exactly the full signature environments read
    from its models. Each model gives the associated
    lexical reports at the original row positions. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema specification)
open Declarations (Typing)
open Setup (Computes)
open Checking (Plain)
open ViveProofs.Surface.Rewrite (Paired)

def family (q : Problem) (σ : Assignment) := Group.initial (world q σ)

private theorem shared (e : z.signatures = q.signatures) : family z = family q := by
  funext σ
  simp only [family,Group.initial,world,e]

structure Models (s : Schema) (ws : Array Work) (rs : Array Inferred) (q : Problem) : Prop where
  env : q.env = s.env
  available : ∀ v, Typing s ws v ↔ ∃ σ, Model q.store σ ∧ family q σ = v
  annotations : ∀ σ, Model q.store σ →
    Paired (fun w row => row.work = w ∧ At s.env none (family q σ) w (emitted q row σ)) ws rs

private theorem witness {rs : Array Inferred}
    (g : Generated (ignored _) q (world q) (Group.language q ws) rs z cs .group)
    (cap : Captures q.store.size (world q)) :
    (∃ ds, Solution q (Group.language q ws) v () ds) ↔ ∃ σ, Model z.store σ ∧ world q σ = v := by
  constructor
  · rintro ⟨ds,⟨σ,m,rfl⟩,src⟩
    obtain ⟨τ,ok,move,_⟩ := g.complete σ () ds m src
    exact ⟨τ,ok,cap σ τ move⟩
  · rintro ⟨σ,m,rfl⟩
    exact ⟨_,⟨σ,g.state.preserves σ m,rfl⟩,g.sound σ m⟩

theorem models (form : Plain (specification work env ts) work r) (run : Computes work env ext ts rows out) :
    Models (specification work env ts) work rows out := by
  let s := specification work env ts
  obtain ⟨c,q,prep,load,solve⟩ := run
  obtain ⟨mid,read,close_⟩ := (Group.stages ..).mp solve
  have ins := Setup.installation (Headers.prepared prep).catalog load
  have re := Replacements.conservative prep form load
  have src := Checking.start prep form load
  obtain ⟨⟨cs,g⟩,_⟩ := Checking.generated src.ready src.shape read
  have fresh_ := Setup.fresh prep ins
  have final := Output.closed close_ (g.state.same.defaults.trans fresh_.noHints)
  have t : out.signatures = q.signatures := final.signatures.trans g.state.same.signatures
  have e : q.env = env := Setup.environment prep ins
  have equiv : family out = world q := by
    rw [shared t]
    funext σ
    unfold family
    rw [Setup.installed_world ins,Setup.clean (Setup.blank prep)]
  refine ⟨((Persistence.solve_keeps.success close_).env.trans g.state.same.env).trans e,?_,?_⟩
  · intro v
    rw [final.models,equiv,←witness g src.ready.inputs.captures,←re.typing]
    simp only [Output.Typing,Group.whole_iff,Solution,Setup.language prep ins,Setup.alternatives prep ins rfl]
    exact exists_and_left.symm
  · intro σ m
    have names_ : Labels q work.toList := fun w h =>
      (prepared prep form.1.distinct.unique (Array.mem_toList.mp h)).after ins.signatures
    have marks_ := ordered read src.ready src.shape names_ (final.models ▸ m)
    unfold Matched at marks_
    rw [e,fresh_.noBinder] at marks_
    rw [equiv,emitted_eq t]
    exact marks_

end ViveProofs.Inference.Bodies.Occurrences.Rows
