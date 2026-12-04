-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Composition
import ViveProofs.Inference.Bodies.World

/-! A prefix that keeps the set of assignments can be
    discharged before producing a hinted judgment. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

theorem Describes.enter {dec : Reading α β} (h : Describes dec z ctx spec result phase)
    (step : Change q z [] phase) (same : ∀ σ, Model q.store σ → Model z.store σ) :
    Describes dec q ctx spec result phase := by
  cases result with
  | error => exact fun σ t ds m => h σ t ds (same σ m)
  | ok i u =>
    obtain ⟨cs,hs,s,r⟩ := h
    have rec_ := (Records.same step.same.defaults).then r s.state
    refine ⟨cs,hs,⟨(erased step).then s.state,s.result,s.sound,?_⟩,rec_⟩
    intro σ t ds m ok
    obtain ⟨τ,v,agrees,value,uses⟩ := s.complete σ t ds (same σ m) ok
    exact ⟨τ,v,fun i hi => agrees i (Nat.lt_of_lt_of_le hi step.size),value,uses⟩

/-- An ordinary suffix adds its demands to a hinted prefix. -/
def follow (r : Policy γ α) (next : Rule (γ × α) β) : Policy γ β :=
  fun g out ds => ∃ a xs ys, r g (a,out.2) xs ∧ next (g,a) out.1 ys ∧ ds = xs ++ ys

theorem chain_plain (first : Policy γ α) (after : Rule (γ × α) β) :
    chain first (plain after) = follow first after := by
  funext σ ⟨b,h⟩ ds
  apply propext
  constructor
  · rintro ⟨x,hs,ks,ps,qs,f,⟨g,rfl⟩,hh,hd⟩
    simp only [List.append_nil] at hh
    exact ⟨x,ps,qs,hh.symm ▸ f,g,hd⟩
  · rintro ⟨x,ps,qs,f,g,hd⟩
    exact ⟨x,h,[],ps,qs,f,⟨g,rfl⟩,(List.append_nil _).symm,hd⟩

theorem Describes.follow {action : Solve α} {next : α → Solve β} (scope_ : Captures q.store.size ctx)
    (one : Describes left q ctx first (action q) phase)
    (two : ∀ x z xs hs, Issued left q ctx first x z xs hs phase →
      Defines right z (extended ctx left x) after (next x z) phase) :
    Describes right q ctx (Conversions.follow first after) ((action >>= next) q) phase := by
  have r := one.bind scope_ (fun x z ps hs h => lift (two x z ps hs h))
  rw [chain_plain] at r
  exact r

/-- An ordinary prefix supplies the inputs of a hinted suffix. -/
def proceed (r : Rule γ α) (next : Policy (γ × α) β) : Policy γ β :=
  fun g out ds => ∃ a xs ys, r g a xs ∧ next (g,a) out ys ∧ ds = xs ++ ys

theorem plain_chain (first : Rule γ α) (after : Policy (γ × α) β) :
    chain (plain first) after = proceed first after := by
  funext σ ⟨b,hs⟩ ds
  apply propext
  constructor
  · rintro ⟨x,ks,hs',ps,qs,⟨g,rfl⟩,f,hh,hd⟩
    change hs = hs' at hh
    exact ⟨x,ps,qs,g,hh.symm ▸ f,hd⟩
  · rintro ⟨x,ps,qs,f,g,hd⟩
    exact ⟨x,[],hs,ps,qs,⟨f,rfl⟩,g,rfl,hd⟩

theorem begin_ {action : Solve α} {next : α → Solve β} (scope_ : Captures q.store.size ctx)
    (one : Defines left q ctx first (action q) phase)
    (two : ∀ x z xs, Generated left q ctx first x z xs phase →
      Describes right z (extended ctx left x) after (next x z) phase) :
    Describes right q ctx (proceed first after) ((action >>= next) q) phase := by
  have h := (lift one).bind_run scope_ (next := next) (after := after) (right := right) (fun x z _ _ eq _ => by
    rw [eq] at one
    obtain ⟨ps,s⟩ := one
    exact two x z ps s)
  rw [plain_chain] at h
  exact h

end ViveProofs.Inference.Bodies.Conversions
