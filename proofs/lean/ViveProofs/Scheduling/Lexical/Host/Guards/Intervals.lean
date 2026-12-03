-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Shape

namespace ViveProofs.Scheduling.Lexical.Host.Guards

abbrev Words := Nat → UInt64

structure Cut where
  slot : Nat
  limit : Nat
  deriving DecidableEq, BEq

def Cut.holds (c : Cut) (ws : Words) := (ws c.slot).toNat < c.limit
instance : Decidable (Cut.holds c ws) := by unfold Cut.holds; infer_instance

/-- A formula about raw word intervals. Tags, signed endpoints,
    and zero padding all reduce to unsigned comparisons. -/
inductive Formula where
  | yes | no | test (cut : Cut)
  | not (p : Formula)
  | and (p q : Formula)
  | or (p q : Formula)
  deriving DecidableEq

namespace Formula

def holds (ws : Words) : Formula → Prop
  | .yes => True
  | .no => False
  | .test c => c.holds ws
  | .not f => ¬ holds ws f
  | .and f g => holds ws f ∧ holds ws g
  | .or f g => holds ws f ∨ holds ws g

def lt (i k : Nat) : Formula :=
  if k = 0 then .no else if k ≥ 2^64 then .yes else .test ⟨i,k⟩

@[simp] theorem lt_holds : (lt i k).holds ws ↔ (ws i).toNat < k := by
  have := (ws i).toNat_lt
  unfold lt; split <;> simp_all [holds]
  split <;> first | rfl | (simp [holds]; omega)

def neg : Formula → Formula
  | .yes => .no | .no => .yes | f => .not f

def both : Formula → Formula → Formula
  | .no,_ | _,.no => .no
  | .yes,q => q
  | p,.yes => p
  | p,q => .and p q

def either : Formula → Formula → Formula
  | .yes,_ | _,.yes => .yes
  | .no,q => q
  | p,.no => p
  | p,q => .or p q

@[simp] theorem neg_holds (p : Formula) : p.neg.holds ws ↔ ¬p.holds ws := by cases p <;> simp [neg,holds]

@[simp] theorem both_holds (p q : Formula) : (p.both q).holds ws ↔ p.holds ws ∧ q.holds ws := by
  unfold both; split <;> simp [holds]

@[simp] theorem either_holds (p q : Formula) : (p.either q).holds ws ↔ p.holds ws ∨ q.holds ws := by
  unfold either; split <;> simp [holds]

def all (f : α → Formula) : List α → Formula
  | [] => .yes | x::xs => (f x).both (all f xs)

def any (f : α → Formula) : List α → Formula
  | [] => .no | x::xs => (f x).either (any f xs)

@[simp] theorem all_holds (items : List α) : (all f items).holds ws ↔ ∀ x ∈ items, (f x).holds ws := by
  induction items <;> simp [all,holds, *]

@[simp] theorem any_holds (items : List α) : (any f items).holds ws ↔ ∃ x ∈ items, (f x).holds ws := by
  induction items <;> simp [any,holds, *]

end Formula

end ViveProofs.Scheduling.Lexical.Host.Guards
