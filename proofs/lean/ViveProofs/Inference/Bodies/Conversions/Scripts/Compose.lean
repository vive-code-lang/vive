-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Scripts.State

/-! Sequential composition observes the intermediate
    world before invoking the second reader. A
    state-only operation contributes no suggestions. -/
namespace ViveProofs.Inference.Bodies.Conversions.Scripts
open Vive.Surface Vive.Surface.Elaboration Unification

open Bodies.Blocks (Config config action observe output)


theorem after_value {read_ : Reading α β} {act : Solve α} {then_ : α → Solve δ} (bound : Captures q.store.size ctx)
    (h : Describes read_ q ctx first (act q))
    (k : ∀ v z cs hs, Issued read_ q ctx first v z cs hs → Tracks z (extended ctx read_ v) more (then_ v)) :
    Tracks q ctx (chain first more) (act >>= then_) := by
  unfold Tracks observe
  rw [bind_assoc]
  apply Describes.bind_run bound h.block
  intro v z _ _ ok _
  rw [ok] at h
  obtain ⟨_,_,made⟩ := h
  exact k v z _ _ made

theorem Tracks.bind {act : Solve α} {next : α → Solve β} (bound : Captures q.store.size ctx)
    (first_ : Tracks q ctx first act)
    (second : ∀ x z cs, Flow q z cs → Tracks z (fun σ => (ctx σ,(x,world z σ))) after (next x)) :
    Tracks q ctx (chain first after) (act >>= next) := by
  unfold Tracks
  rw [Blocks.split_observe]
  apply Describes.bind_run bound first_
  rintro ⟨x,u⟩ z cs _ hit gen
  cases Blocks.end_state hit
  exact second _ _ _ gen.move

def sequence (first : Policy γ (α × World)) (next : α → Policy World (β × World)) :=
  chain first (fun g => next g.2.1 g.2.2)

theorem Tracks.sequence {act : Solve α} {next : α → Solve β} (bound : Captures q.store.size ctx)
    (first_ : Tracks q ctx rule act)
    (second : ∀ x z cs, Flow q z cs → Tracks z (world z) (rules x) (next x)) :
    Tracks q ctx (Scripts.sequence rule rules) (act >>= next) :=
  Tracks.bind bound first_ fun x z cs h => (second x z cs h).congr fun _ _ _ => Iff.rfl

def continueWith (first : Rule γ (α × World)) (next : α → Policy World (β × World)) :=
  proceed first (fun g => next g.2.1 g.2.2)

theorem beginWith {act : Solve α} {next : α → Solve β} (bound : Captures q.store.size ctx)
    (first_ : Blocks.Tracks q ctx rule act)
    (second : ∀ x z cs, Flow q z cs → Tracks z (world z) (rules x) (next x)) :
    Tracks q ctx (continueWith rule rules) (act >>= next) := by
  have h := Tracks.sequence (rules := rules) (next := next) bound (Tracks.lift first_) second
  rw [sequence,plain_chain] at h
  exact h

theorem after_rule {read_ : Reading α β} {act : Solve α} {then_ : α → Solve δ} (bound : Captures q.store.size ctx)
    (h : Describes read_ q ctx first (act q))
    (k : ∀ v z cs hs, Issued read_ q ctx first v z cs hs → Blocks.Tracks z (extended ctx read_ v) more (then_ v)) :
    Tracks q ctx (follow first more) (act >>= then_) := by
  rw [←chain_plain]
  exact after_value bound h (fun v z cs hs r => Tracks.lift (k v z cs hs r))

def mapFinal (first : Policy γ (α × World)) (f : γ → α → World → β × World) : Policy γ (β × World) :=
  fun g out ds => ∃ a w, first g ((a,w),out.2) ds ∧ out.1 = f g a w

theorem Tracks.mapFinal {ctx : Assignment → γ} {f : γ → α → World → β × World}
    {act : Solve α} {next : α → Solve β} (bound : Captures q.store.size ctx)
    (first_ : Tracks q ctx rule act)
    (second : ∀ x z cs, Flow q z cs → Blocks.Tracks z (fun σ => (ctx σ,(x,world z σ))) (Rule.value fun g => f g.1 g.2.1 g.2.2) (next x)) :
    Tracks q ctx (Scripts.mapFinal rule f) (act >>= next) := by
  have h := Tracks.bind (after := plain (Rule.value fun g => f g.1 g.2.1 g.2.2)) (next := next) bound first_
    (fun x z cs step => Tracks.lift (second x z cs step))
  apply h.congr
  intro σ ⟨out,opts⟩ ds
  constructor
  · rintro ⟨⟨a,w⟩,l,r,ps,qs,src,⟨⟨eq,rfl⟩,rfl⟩,hs,us⟩
    simp only [List.append_nil] at hs us
    exact ⟨a,w,by rwa [hs,us],eq⟩
  · rintro ⟨a,w,body,hit⟩
    exact ⟨(a,w),opts,[],ds,[],body,⟨⟨hit,rfl⟩,rfl⟩,by simp,by simp⟩

def thenFixed (first : Policy γ (α × World)) (f : α → World → β × World) : Policy γ (β × World) :=
  fun g out ds => ∃ a w, first g ((a,w),out.2) ds ∧ out.1 = f a w

theorem Tracks.thenFixed {act : Solve α} {next : α → Solve β} (bound : Captures q.store.size ctx)
    (first_ : Tracks q ctx rule act)
    (second : ∀ x z cs, Flow q z cs → Blocks.Tracks z (world z) (Rule.value (f x)) (next x)) :
    Tracks q ctx (Scripts.thenFixed rule f) (act >>= next) := by
  exact Tracks.mapFinal (f := fun _ x => f x) bound first_ (fun x z cs h => (second x z cs h).congr fun _ _ _ => Iff.rfl)

end ViveProofs.Inference.Bodies.Conversions.Scripts
