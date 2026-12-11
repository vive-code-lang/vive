-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flat
import Vive.Core.CallFrame.Model

namespace Vive.Core.VacantSuffix

/-- Every cell in [first, limit) of this table is vacant. -/
structure Fact where
  table : Nat
  first : Nat
  limit : Nat
  deriving DecidableEq

/-- A literal put in the known suffix consumes one vacancy. All strictly
    higher indices remain available. -/
def put? (fact : Option Fact) (op : Op) : Option Fact := do
  let f ← fact
  let .sput table (.lit i) _ := op | none
  if table = f.table ∧ f.first ≤ i.toNat ∧ i.toNat < f.limit then
    some { f with first := i.toNat + 1 }
  else none

def common (a b : Option Fact) : Option Fact := if a = b then a else none

def retain (f : Option Fact) (plan : CallFrame.Plan) (ok : Bool) (op : Op) :=
  f.filter fun v => CallFrame.keeps plan v.table ok op

/-- The outer option omits an impossible edge. The inner one records what
    is known about the table on a possible edge. -/
def effect (f : Option Fact) (ok : Bool) (op : Op) (plan : CallFrame.Plan := {}) : Option (Option Fact) :=
  match op with
  | .sinit table (.lit n) => some (if ok then some ⟨table, 0, n.toNat⟩ else none)
  | .sput .. =>
    match put? f op with
    | some next => if ok then some (some next) else none
    | none => some (retain f plan ok op)
  | _ => some (retain f plan ok op)

theorem fact_weaker (h : y = none ∨ y = x) :
    (effect y ok op plan).join = none ∨
    (effect y ok op plan).join = (effect x ok op plan).join := by
  rcases h with rfl | rfl
  · unfold effect
    split
    · exact .inr rfl
    · exact .inl rfl
    · exact .inl rfl
  · exact .inr rfl

theorem effect_possible :
    (effect f false op plan).isSome = (put? f op).isNone := by
  unfold effect
  split
  · cases f <;> rfl
  · split <;> simp_all
  · cases f with
    | none => rfl
    | some fact =>
      unfold put?
      simp only [bind, Option.bind]
      split <;> simp_all

def outcomes (plan : CallFrame.Plan) (mayRefuse : Nat → Op → Bool) (pc : Nat)
    (f : Option Fact) : Instr → List (Nat × Option Fact)
  | .jump dst => [(dst, f)]
  | .step op yes no =>
    (yes, (effect f true op plan).join) ::
      (if mayRefuse pc op then (effect f false op plan).toList.map (no, ·) else [])
  | _ => []

theorem outcomes_monotone : Analysis.Flat.Monotone (outcomes plan mayRefuse) := by
  intro pc x ins k out edge y fit
  cases ins with
  | ret | fault => contradiction
  | jump dst =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp edge)
    exact ⟨y, List.mem_cons_self, fit⟩
  | step op yes no =>
    rcases List.mem_cons.mp edge with chosen | refusal
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj chosen
      exact ⟨_, List.mem_cons_self, fact_weaker fit⟩
    split at refusal <;> try contradiction
    rename_i allowed
    obtain ⟨_, atFact, eq⟩ := List.mem_map.mp refusal
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have taken := Option.mem_def.mp (Option.mem_toList.mp atFact)
    have possible : (effect y false op plan).isSome := by
      rcases fit with rfl | rfl
      · rw [effect_possible]; rfl
      · rw [taken]; rfl
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp possible
    have less := fact_weaker (ok := false) (op := op) (plan := plan) fit
    rw [taken, ht] at less
    exact ⟨t, by simp [outcomes, allowed, ht], less⟩

abbrev advance (code : Array Instr) (plan : CallFrame.Plan) (pc : Nat) (f : Option Fact)
    (mayRefuse : Nat → Op → Bool := fun _ _ => true) :=
  Analysis.Flat.edges (outcomes plan mayRefuse) code pc f

def solve (code : Array Instr) (plan : CallFrame.Plan) (mayRefuse : Nat → Op → Bool := fun _ _ => true) :=
  Analysis.Flat.solve (outcomes plan mayRefuse) code

structure Certificate (code : Array Instr) (plan : CallFrame.Plan := {})
    (mayRefuse : Nat → Op → Bool := fun _ _ => true) where
  states : Array (Option (Option Fact))
  closed : solve code plan mayRefuse = some states

def Certificate.provesPut (c : Certificate code plan mayRefuse) (pc : Nat) (op : Op) : Bool :=
  (put? ((c.states[pc]?).join.join) op).isSome

def seeds : Instr → Bool
  | .step (.sinit _ (.lit _)) .. => true
  | _ => false

/-- The admission walker follows this predicate at each visited step. -/
def possible (v : Option (Certificate code plan mayRefuse)) (pc : Nat) (op : Op) :=
  mayRefuse pc op && !v.any (·.provesPut pc op)

/-- The caller supplies the refusal edges in its control flow. A raw machine
    analysis can include both edges of every primitive and call. -/
def analyze (code : Array Instr) (plan : CallFrame.Plan := {})
    (mayRefuse : Nat → Op → Bool := fun _ _ => true) : Option (Certificate code plan mayRefuse) := do
  unless code.any seeds do none
  match h : solve code plan mayRefuse with
  | some states => some ⟨states, h⟩
  | none => none

end Vive.Core.VacantSuffix
