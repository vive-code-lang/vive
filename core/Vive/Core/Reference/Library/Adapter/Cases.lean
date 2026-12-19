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

/-- Accept a procedure only with a budget and proof for every input. -/
abbrev Certify (spec : I → Call) := (p : Checked) → (q : CheckedProc) → Option (Implementation spec p q)

/-- Use a proved worker at the arguments and initial memory of its symbolic pattern. -/
@[inline] def Pattern.worker [DecidableEq W] [DecidableEq V] {e : World K W V} {spec : I → Call}
    (t : Pattern W V) (request : K → I) (meaning : ∀ x, t.eval (e x) = spec (request x))
    (read : ∀ q, Option (Implementation spec p q)) : Summarize e p := fun q f m => do
  if h : f = t.args ∧ m = 0 then
    let c ← read q
    return ⟨t.ok,t.out,t.final,c.cost,false,fun x => by
      have ran := c.executes (request x)
      rw [←meaning x] at ran
      rw [h.1,h.2]; exact ran,by intro bad; contradiction⟩
  none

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

/-- Symbolic cases may carry extra facts or computed values for each input.
    Completeness recovers the original request in at least one case. -/
structure Family (spec : I → Call) (K W V : Type) (p : Checked) where
  all : List K
  covers : ∀ k, k ∈ all
  input : K → Type
  request : (k : K) → input k → I
  complete : ∀ i, ∃ k x, request k x = i
  world : (s : K) → World (input s) W V
  pattern : K → Pattern W V
  meaning : ∀ s x, (pattern s).eval (world s x) = spec (request s x)
  reader : (s : K) → Reader (world s) p

def Cases.family (c : Cases spec K W V p) : Family spec K W V p where
  all := c.all
  covers := c.covers
  input := Sample c.classify
  request _ := Subtype.val
  complete x := ⟨c.classify x,⟨x,rfl⟩,rfl⟩
  world := c.world
  pattern := c.pattern
  meaning := c.meaning
  reader := c.reader

namespace Family
abbrev Projection (c : Family spec K W V p) (g : Call → Call) :=
  (s : K) → Option {t : Pattern W V // ∀ x, t.eval (c.world s x)=g ((c.pattern s).eval (c.world s x))}
private def correct (c : Family spec K W V p) (g : Call → Call) (q : CheckedProc) (s : K) (n fuel : Nat) :=
  ∀ x : c.input s, let call := g (spec (c.request s x))
    call.units = n → call.runs p q fuel
private def validate (c : Family spec K W V p) (g : Call → Call) (select : c.Projection g) (q : CheckedProc) (s : K) :
    Option (Plan (c.correct g q s)) := do
  let ⟨pat,h⟩ ← select s
  let proof ← (c.reader s).check q pat.args pat.out pat.ok (final := pat.final)
  return ⟨proof.cost,fun _ _ enough x eq => by
    have same := (h x).trans (congrArg g (c.meaning s x))
    rw [←eq,←same] at enough
    rw [←same]
    exact (proof.executes x).extend enough⟩

@[nospecialize] def inspect? (c : Family spec K W V p) (g : Call → Call) (select : c.Projection g) (q : CheckedProc) :
    Option (Implementation (g ∘ spec) p q) := do
  let plan ← Plan.partition c.all c.covers (c.validate g select q)
  return ⟨plan.cost,fun x => by
    obtain ⟨s,v,rfl⟩ := c.complete x
    exact plan.proves _ _ (Nat.le_refl _) s v rfl⟩

def certify? (c : Family spec K W V p) (q : CheckedProc) : Option (Implementation spec p q) :=
  c.inspect? id (fun s => some ⟨c.pattern s,fun _ => rfl⟩) q
end Family

@[nospecialize] def Cases.certify? (c : Cases spec K W V p) (q : CheckedProc) : Option (Implementation spec p q) :=
  c.family.certify? q

end Vive.Core.Reference.Library.Adapter
