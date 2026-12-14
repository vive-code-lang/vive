-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeProtocol.Select
import ViveProofs.Libraries.StructuralKeys.Relation

/-! The policy can change on either exit of a projection or settlement.
    Its state may track more than the physical policy and Reference memory. -/
namespace ViveProofs.Libraries.Authored.DequeProtocol.Projected
open Vive.Core Reference Library Collection

structure State where
  policy : Value
  mem : Memory

structure Key (plan : StructuralKeys.Plan) (needle : Value) where
  value : Value
  ready : plan.Ready value
  order : UInt64
  rank : IndexedSort.Rank plan.order value needle order

theorem Key.bound (k : Key plan needle) : k.order.toNat ≤ 2 := by
  rcases k.rank.values with h|h|h <;> rw [h] <;> decide

theorem Key.unique (k : Key plan needle) (h : IndexedSort.Rank plan.order k.value needle r) :
    r=k.order := by
  have left := h.left.trans k.rank.left.symm
  have right := h.right.trans k.rank.right.symm
  rcases h.values with a|a|a <;> rcases k.rank.values with b|b|b <;> simp_all

inductive Visit (plan : StructuralKeys.Plan) (needle : Value) (σ : Type)
  | refused (state : State)
  | acquired (state : State) (key : Key plan needle) (settled : Except State σ)

structure Model (plan : StructuralKeys.Plan) (needle : Value) (σ : Type) where
  observe : σ → State
  visit : σ → Nat → Visit plan needle σ

structure Outcome where
  state : State
  answer : Option (Nat × Bool)

variable (f : Model plan needle σ)

def run (s : Search) (x : σ) : Outcome :=
  if h : s.scan.active then
    match f.visit x s.scan.logical with
    | .refused t | .acquired _ _ (.error t) => ⟨t,none⟩
    | .acquired _ k (.ok y) => run (s.advance h k.order.toNat) y
  else ⟨f.observe x,s.answer⟩
termination_by s.scan.budget
decreasing_by apply Search.smaller

/-- Successful visits that agree on the comparison at each index follow
    exactly the caller-driven binary search, including its wrap probe. -/
theorem follows (s : Search) (x : σ) (ranks : Nat → Nat)
    (same : ∀ x i t k y, i<s.ring.len → f.visit x i = .acquired t k (.ok y) → k.order.toNat = ranks i)
    (success : (run f s x).answer=some answer) :
    answer=(s.final ranks).answer := by
  rw [run] at success
  rw [Search.final]
  by_cases h : s.scan.active
  · rw [dif_pos h] at success ⊢
    cases eq : f.visit x s.scan.logical with
    | refused t => simp [eq] at success
    | acquired t k settled =>
      cases settled with
      | error t => simp [eq] at success
      | ok y =>
        simp only [eq] at success
        rw [←same _ _ _ _ _ (Scan.Valid.probe s.scan s.valid s.sound h).1 eq]
        exact follows (s.advance h k.order.toNat) y ranks same success
  · simp only [dif_neg h,Option.some.injEq] at success ⊢
    exact success.symm
termination_by s.scan.budget
decreasing_by apply Search.smaller

theorem selected (r : Ring.Request) (x : σ) (cut : Decision.Cut r.ring.len ranks u)
    (same : ∀ x i t k y, i<r.ring.len → f.visit x i = .acquired t k (.ok y) → k.order.toNat = ranks i)
    (success : (run f (Search.begin_ r) x).answer=some answer) :
    answer=expected r ranks u :=
  (follows f _ x ranks same success).trans (Search.selected r cut)

/-- Accessing the next resident and answering with a structural rank cannot
    fail. A refusal comes from the client on a live logical index. -/
theorem refused (s : Search) (x : σ) (bad : run f s x = ⟨last,none⟩) :
    ∃ y i, i<s.ring.len ∧ (f.visit y i = .refused last ∨
      ∃ t k, f.visit y i = .acquired t k (.error last)) := by
  rw [run] at bad
  by_cases a : s.scan.active
  · rw [dif_pos a] at bad
    have inside := (Scan.Valid.probe s.scan s.valid s.sound a).1
    cases h : f.visit x s.scan.logical with
    | refused t =>
      rw [h] at bad
      have e : t=last := congrArg Outcome.state bad
      exact ⟨x,_,inside,.inl (e ▸ h)⟩
    | acquired t k next =>
      rw [h] at bad
      cases next with
      | error e =>
        have eq : e=last := congrArg Outcome.state bad
        exact ⟨x,_,inside,.inr ⟨t,k,eq ▸ h⟩⟩
      | ok y => exact refused (s.advance a k.order.toNat) y bad
  · simp [a] at bad
termination_by s.scan.budget
decreasing_by apply Search.smaller

end ViveProofs.Libraries.Authored.DequeProtocol.Projected
