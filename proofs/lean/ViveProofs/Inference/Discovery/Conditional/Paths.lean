-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Conditional.Installed

/-! A source derivation can start at a known signature slot or
    an ordinary lexical fact, follow aliases in either direction
    and project components through any number of calls. If each
    receiver is determined, ordinary pointwise type assignments
    characterize the guarded solution set. -/

namespace ViveProofs.Inference.Discovery.Conditional

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

def Mentioned (ds : Array Decl) (rs : Rules) (c : Clause) := ∃ d ∈ ds, c ∈ rs d

theorem Mentioned.holds (h : Mentioned ds rules c) : c.holds (ModelSet q ds rules) :=
  let ⟨d,mem,seen⟩ := h
  (closed (Model q.store) ds rules).all d mem c seen

theorem linked (h : Mentioned ds rules (connects a (some b))) (m : ModelSet q ds rules σ) : σ b = σ a :=
  h.holds σ m b rfl

inductive Derived (q : Problem) (ds : Array Decl) (rs : Rules) : Var → Ty → Prop where
  | initial (seed : Forced (Model q.store) i t) : Derived q ds rs i t
  | fact (has : Mentioned ds rs (.fact p)) (seed : Forced p i t) : Derived q ds rs i t
  | send (has : Mentioned ds rs (connects i (some j))) (seed : Derived q ds rs i t) : Derived q ds rs j t
  | receive (has : Mentioned ds rs (connects i (some j))) (seed : Derived q ds rs j t) : Derived q ds rs i t
  | project (has : Mentioned ds rs (component pick i j)) (seed : Derived q ds rs i t) (at_ : pick t = some u) :
      Derived q ds rs j u

theorem Derived.forced (h : Derived q ds rules i t) : Forced (ModelSet q ds rules) i t := by
  induction h with
  | initial seed => exact seed.restrict (closed _ _ _).initial
  | fact has seed => exact seed.restrict has.holds
  | send has _ ih => exact fun σ m => (linked has m).trans (ih σ m)
  | receive has _ ih => exact fun σ m => (linked has m).symm.trans (ih σ m)
  | project has _ found ih => exact component_forced has.holds ih found

theorem Derived.obtains (path : Derived q ds rs i t) (profile : Profile q ds rs) (valid : Valid q.store)
    (ok : ExistsModel (ModelSet q ds rs)) (slot : OpenSlot q i) (allowed : Permits q ds i t) : Obtains q ds i t :=
  (obtains_iff profile valid ok slot allowed).mpr path.forced

def Ground (q : Problem) (ds : Array Decl) (rules : Rules) (σ : Assignment) :=
  Model q.store σ ∧ ∀ d ∈ ds, ∀ c ∈ rules d, c.realized σ

def Resolved (q : Problem) (ds : Array Decl) (rules : Rules) :=
  ∀ v law, Mentioned ds rules (.read v law) → ∃ t, Forced (ModelSet q ds rules) v t

theorem grounded {q : Problem} (m : Ground q ds rules σ) : ModelSet q ds rules σ := realized m.1 m.2

theorem ground_iff (resolved : Resolved q ds rules) : ModelSet q ds rules σ ↔ Ground q ds rules σ := by
  refine ⟨fun m => ⟨(closed _ _ _).initial σ m,?_⟩,grounded⟩
  intro d md c mc
  have has : Mentioned ds rules c := ⟨d,md,mc⟩
  cases c with
  | fact p => exact has.holds σ m
  | read v p =>
    obtain ⟨t,forced⟩ := resolved v p has
    change p (σ v) σ
    rw [forced σ m]
    exact has.holds t forced σ m

theorem ground_obtains (profile : Profile q ds rules) (valid : Valid q.store) (ok : ∃ σ, Ground q ds rules σ)
    (anchors : ∀ v law, Mentioned ds rules (.read v law) → ∃ ty, Derived q ds rules v ty)
    (slot : OpenSlot q i) (allowed : Permits q ds i t) : Obtains q ds i t ↔ Forced (Ground q ds rules) i t := by
  have all : Resolved q ds rules := by
    intro v law hit
    obtain ⟨ty,path⟩ := anchors v law hit
    exact ⟨ty,path.forced⟩
  obtain ⟨σ,good⟩ := ok
  rw [obtains_iff profile valid ⟨σ,grounded good⟩ slot allowed]
  simp only [Forced,ground_iff all]

end ViveProofs.Inference.Discovery.Conditional
