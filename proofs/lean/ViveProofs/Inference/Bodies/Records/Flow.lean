-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Term
import ViveProofs.Inference.Bodies.Group.Joint

/-! A lexical step with a determined outgoing scope keeps
    the next statement's receivers grounded. Formal
    parameters enter in their written order. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

open Blocks (Tracks Delta output sequence)

def UniformOn (q : Problem) (ctx : Assignment → γ) :=
  ∀ σ τ, Model q.store σ → Model q.store τ → ctx σ = ctx τ

def Determines (r : Rule γ (α × World)) :=
  ∀ g x v ds w us, r g (x,v) ds → r g (x,w) us → v = w

theorem followed {act : Solve α} {next : α → Solve β} (scope : Captures q.store.size ctx)
    (uniform : UniformOn q ctx) (precise : Determines first) (first_ : Tracks q ctx first act)
    (second : ∀ x z cs, Delta q z cs → Uniform z → Tracks z (world z) (rules x) (next x)) :
    Tracks q ctx (Blocks.sequence first rules) (act >>= next) := by
  unfold Tracks
  rw [Blocks.split_observe]
  apply Defines.bind_run scope first_
  rintro ⟨x,u⟩ z cs hit gen
  have eq : u = z := Blocks.end_state hit
  subst u
  have stable : Uniform z := by
    intro σ τ a b
    have left := gen.sound σ a
    have right := gen.sound τ b
    rw [uniform σ τ (gen.state.preserves σ a) (gen.state.preserves τ b)] at left
    exact precise _ _ _ _ _ _ left right
  exact (second x z cs gen.state stable).congr fun _ _ _ => Iff.rfl

theorem fixed_params (l : Group.Parameters g ns ts v) (r : Group.Parameters g ns ts w) : v = w := by
  induction l generalizing w with
  | nil => cases r; rfl
  | cons _ _ ih => cases r; apply ih; assumption

theorem placed (fs : List Formal) : Determines (Group.placed fs) :=
  fun _ _ _ _ _ _ l r => fixed_params l.1 r.1

structure Entry (env : TypeEnv) (allowed : Token → Prop) (q : Problem) : Prop where
  context : Context env allowed q
  result : Ordinary q.env q.result
  settled : q.pending.isEmpty

theorem Entry.after (h : Entry env allowed q) (step : Change q z cs (.within level)) (u : Uniform z) : Entry env allowed z := by
  exact ⟨⟨step.same.env.trans h.context.matches_,h.context.layout,h.context.basic.after step,u⟩,
    by rw [step.same.env,step.same.result]; exact h.result,step.same.settled.symm ▸ h.settled⟩

end ViveProofs.Inference.Bodies.Records
