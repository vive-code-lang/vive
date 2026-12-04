-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Generation

/-! Composing two inference passes concatenates their
    ordered source hints. It preserves the correspondence
    on still-open cells, even when a later equality gives
    an earlier conversion operand an exact type. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

def chain (a : Policy γ α) (b : Policy (γ × α) β) : Policy γ β :=
  fun g out ds => ∃ x hs ks ps qs, a g (x,hs) ps ∧ b (g,x) (out.1,ks) qs ∧ out.2 = hs ++ ks ∧ ds = ps ++ qs

theorem Describes.bind_run {action : Solve α} {next : α → Solve β} (scope_ : Captures q.store.size ctx)
    (one : Describes left q ctx first (action q) phase)
    (two : ∀ x z xs hs, action q = .ok x z → Issued left q ctx first x z xs hs phase →
      Describes right z (extended ctx left x) after (next x z) phase) :
    Describes right q ctx (chain first after) ((action >>= next) q) phase := by
  change Describes _ _ _ _ (EStateM.bind action next q) phase
  unfold EStateM.bind
  cases eq : action q with
  | error e z =>
    rw [eq] at one
    rintro σ t ds model ⟨x,l,_,ps,_,p,_⟩
    exact one σ (x,l) ps model p
  | ok x z =>
    rw [eq] at one
    obtain ⟨xs,hs,a⟩ := one
    have b := two x z xs hs eq a
    change Describes _ _ _ _ (next x z) phase
    cases eq : next x z with
    | error e u =>
      rw [eq] at b
      rintro σ ⟨t,_⟩ ds model ⟨v,l,r,ps,qs,p,k,_⟩
      obtain ⟨τ,n,agree,value,_⟩ := a.complete model p
      exact b τ (t,r) qs n (by simpa [extended,scope_ _ _ agree,value] using k)
    | ok y u =>
      rw [eq] at b
      obtain ⟨ys,ks,b⟩ := b
      have all : Scoped u.store.size (hs ++ ks) :=
        List.forall_mem_append.mpr ⟨a.scoped.grow b.move.size,b.scoped⟩
      refine ⟨xs ++ ys,hs ++ ks,⟨a.move.then b.move,⟨b.bound,all⟩,?_,?_⟩,a.records.then b.records b.move⟩
      · intro σ m
        exact ⟨_,_,_,_,_,a.sound (b.move.models m),b.sound m,hints_append ..,List.map_append⟩
      rintro σ ⟨t,hs'⟩ ds model ⟨v,l,r,ps,qs,p,k,rfl,rfl⟩
      obtain ⟨τ,n,agree,value,adv,uses⟩ := a.complete model p
      have law : after (extended ctx left x τ) (t,r) qs := by simpa [extended,scope_ _ _ agree,value] using k
      obtain ⟨ρ,m,eqv,val,other,more⟩ := b.complete n law
      refine ⟨ρ,m,agree.then a.move.size eqv,Prod.ext val ?_,?_⟩
      · change hints (hs ++ ks) ρ = l ++ r
        rw [hints_append,a.scoped.agree eqv,adv,other]
      · change demands ρ (xs ++ ys) = ps ++ qs
        have d : demands ρ (xs ++ ys) = demands ρ xs ++ demands ρ ys := List.map_append
        rw [d,a.values.state.bounded.agrees eqv,uses,more]

theorem Describes.bind {action : Solve α} {next : α → Solve β} (capture : Captures q.store.size ctx)
    (one : Describes left q ctx first (action q) phase)
    (two : ∀ x z xs hs, Issued left q ctx first x z xs hs phase → Describes right z (extended ctx left x) after (next x z) phase) :
    Describes right q ctx (chain first after) ((action >>= next) q) phase :=
  one.bind_run capture fun x z xs hs _ => two x z xs hs

end ViveProofs.Inference.Bodies.Conversions
