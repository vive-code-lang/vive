-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Table
import Vive.Core.Optimize.BitDemand

namespace ViveProofs.Optimization.WordFacts.Feedback
open Vive.Core SSA SSA.WordFacts

open Lean.Order

def Safe (c : Context) (run : StateM Cache α) := ∀ s, Accurate c s → Accurate c (run s).2

private theorem pure_ : Safe c (pure a) := fun _ h => h

theorem Safe.next_ (h : Safe c action) (rest : ∀ x, Safe c (f x)) : Safe c (action >>= f) :=
  fun _ valid => rest _ _ (h _ valid)

private theorem list {f : β → α → StateM Cache (ForInStep α)} (h : ∀ x a, Safe c (f x a)) :
    Safe c (forIn (xs : List β) start f) := by
  induction xs generalizing start with
  | nil => exact pure_
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply (h x start).next_
    intro step
    cases step
    · exact pure_
    · exact ih

theorem word (c : Context) (v : Word) : Safe c (wordFacts c v) :=
  fun _ h => (wordFacts_sound c v _ h).1

theorem operand (c : Context) (dst src : Word) : Safe c (BitDemand.operandFacts c dst src) := by
  unfold BitDemand.operandFacts
  repeat' first | exact word _ _ | exact pure_ | split

theorem operands (c : Context) (f : Bin) (a b : Word) (need : UInt64) :
    Safe c (BitDemand.operands (BitDemand.operandFacts c) f a b need) := by
  unfold BitDemand.operands
  cases f <;> repeat first | exact pure_ | apply (operand _ _ _).next_; intro _

theorem propagates (c : Context) (v : SSA.Value) (d : BitDemand.Demand) : Safe c (BitDemand.propagate c v d) := by
  unfold BitDemand.propagate
  dsimp only
  repeat' first
    | exact pure_
    | apply (word _ _).next_; intro _
    | apply (operands _ _ _ _ _).next_; intro _
    | split

theorem drain (c : Context) (d : BitDemand.Demand) : Safe c (BitDemand.drain c d) := by
  apply BitDemand.drain.fixpoint_induct c (fun f => ∀ d, Safe c (f d))
  · let Out := FlatOrder (({}, {}) : BitDemand.Demand × Cache)
    apply admissible_pi_apply (fun (_ : BitDemand.Demand) (f : Cache → Out) => Safe c f)
    intro d
    apply admissible_pi_apply (fun s (r : Out) => Accurate c s → Accurate c r.2)
    intro s
    apply admissible_flatOrder
    exact fun _ => .empty
  · intro recur ok work cache valid
    dsimp only
    split
    · exact valid
    · exact ok _ _ (propagates _ _ _ _ valid)

theorem solve (c : Context) (given : BitDemand.Inputs) (exits : BitDemand.Exits) : Safe c (BitDemand.solve c given exits) :=
  drain c _

theorem Safe.andThen (h : Safe c action) (rest : ∀ x, Ensures (Accurate c) prop (f x)) :
    Ensures (Accurate c) prop (action >>= f) := fun _ valid => rest _ _ (h _ valid)

theorem array {f : β → α → StateM Cache (ForInStep α)} (h : ∀ x a, Safe c (f x a)) :
    Safe c (forIn (xs : Array β) start f) := by
  rw [←Array.forIn_toList]
  exact list h

end ViveProofs.Optimization.WordFacts.Feedback
