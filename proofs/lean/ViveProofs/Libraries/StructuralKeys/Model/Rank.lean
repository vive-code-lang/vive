-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Model

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

private def cellsLE (a b : List UInt64) : Decidable (precedes a b) :=
  match a,b with
  | [],_ => isTrue True.intro
  | _::_,[] => isFalse id
  | x::xs,y::ys =>
    letI := cellsLE xs ys
    inferInstanceAs (Decidable (x.toNat ≤ y.toNat ∧ (x = y → precedes xs ys)))

private def keyLE (k : Plan) (x y : Value) : Decidable (k.order.le x y) :=
  match k with
  | .atom a => inferInstanceAs (Decidable (a.number x ≤ a.number y))
  | .owner => cellsLE (cells x) (cells y)
  | .empty => isTrue True.intro
  | .field i k rest =>
    let a := Keys.Field x i
    let b := Keys.Field y i
    letI := keyLE k a b
    letI := keyLE k b a
    letI := keyLE rest x y
    inferInstanceAs (Decidable (k.order.le a b ∧ (k.order.le b a → rest.order.le x y)))

instance (k : Plan) (x y : Value) : Decidable (k.order.le x y) := keyLE k x y

/-- Three-way result computed from the mathematical ordering. -/
def Plan.rank (k : Plan) (x y : Value) : UInt64 :=
  if k.order.le x y then if k.order.le y x then 1 else 0 else 2

theorem Plan.ranks (h : Rank k.order x y tag) : Plan.rank k x y = tag := by
  unfold rank
  simp only [←h.left,←h.right]
  rcases h.values with rfl|rfl|rfl <;> decide

end ViveProofs.Libraries.StructuralKeys
