-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Reader
import Vive.Core.Reference.Library.Adapter.Partition

/-! A library describes each call independently of its program. A finite
    partition supplies symbolic inputs, postconditions and instruction
    readers. Matching every path produces a proof for every input. -/
namespace Vive.Core.Reference.Library.Adapter
variable {W V : Type}

structure Call where
  args : Slots
  initial : Memory
  policy : RunPolicy
  units : Nat
  ok : Bool
  out : Slots
  final : Memory

def Call.runs (c : Call) (p : Checked) (q : CheckedProc) (fuel : Nat) :=
  Returns p c.policy fuel (Machine.frame q c.args) c.initial c.ok c.out c.final

structure Pattern (W V : Type) where
  args : Template W V
  ok : Bool
  out : Template W V
  final : Nat := 0

def Pattern.eval (m : Pattern W V) (e : Env W V) : Call :=
  ⟨e.slots m.args,e.memory 0,e.policy,e.units,m.ok,e.slots m.out,e.memory m.final⟩

variable {I K : Type}

structure Implementation (spec : I → Call) (p : Checked) (q : CheckedProc) where
  cost : Cost
  executes : ∀ x, (spec x).runs p q (cost.bound (spec x).units)

abbrev Sample (classify : I → K) (k : K) := {i : I // classify i = k}

structure Cases (spec : I → Call) (K W V : Type) (p : Checked) where
  all : List K
  covers : ∀ k, k ∈ all
  classify : I → K
  world : (s : K) → World (Sample classify s) W V
  pattern : K → Pattern W V
  meaning : ∀ s d, (pattern s).eval (world s d) = spec d.val
  reader : (s : K) → Reader (world s) p

variable {spec : I → Call} [DecidableEq W] [DecidableEq V]

private def Cases.correct (c : Cases spec K W V p) (q : CheckedProc) (s : K) (n fuel : Nat) :=
  ∀ x : Sample c.classify s, (spec x.val).units = n → (spec x.val).runs p q fuel

private def Cases.validate (c : Cases spec K W V p) (q : CheckedProc) (s : K) :
    Option (Plan (c.correct q s)) := do
  let pat := c.pattern s
  let proof ← (c.reader s).check q pat.args pat.out pat.ok (final := pat.final)
  return ⟨proof.cost,fun _ _ enough x eq => by
    rw [←eq,←c.meaning s x] at enough
    rw [←c.meaning s x]
    exact (proof.executes x).extend enough⟩

@[nospecialize] def Cases.certify? (c : Cases spec K W V p) (q : CheckedProc) : Option (Implementation spec p q) := do
  let plan ← Plan.partition c.all c.covers (c.validate q)
  return ⟨plan.cost,fun x => plan.proves _ _ (Nat.le_refl _) (c.classify x) ⟨x,rfl⟩ rfl⟩

end Vive.Core.Reference.Library.Adapter
