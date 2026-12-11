-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow.Graph
import Vive.Analysis.Flow.Solver
import Vive.Core.IR.Arg

namespace Vive.Analysis.ForwardLoads
open Core.IR

/-- The last successful access to this cell supplied a value still available
in a literal or a word slot. Both the index and the value can be clobbered. -/
structure Cell where
  owner : Nat
  index : Arg
  value : Arg
  deriving DecidableEq

abbrev Facts := List Cell

private def join (a b : Facts) : Facts := a.filter (b.contains ·)

@[inline] def Cell.retained (stable : Nat → Bool) (c : Cell) :=
  stable c.owner && c.index.onRegister stable && c.value.onRegister stable

def forget (dst : Nat) (facts : Facts) := facts.filter (Cell.retained (· != dst))

/-- Keep at most n observations after a write, newest first. -/
private def recent (dst : Nat) : Facts → Nat → Facts
  | [], _ | _, 0 => []
  | cell :: rest, n+1 =>
    if cell.retained (· != dst) then cell :: recent dst rest n else recent dst rest (n+1)

def remember (dst : Nat) (facts : Facts) (cell : Cell) :=
  cell :: recent dst facts (factLimit - 1)

theorem remember_eq (dst : Nat) (facts : Facts) (cell : Cell) :
    remember dst facts cell = (cell :: forget dst facts).take factLimit := by
  have kept (rows : Facts) (n : Nat) : recent dst rows n = (forget dst rows).take n := by
    induction rows generalizing n with
    | nil => simp [recent, forget]
    | cons c rows ih =>
      cases n with
      | zero => simp [recent]
      | succ n =>
        cases hit : c.retained (· != dst) <;> simp [recent, forget, ih, hit]
  rw [remember, kept]
  rfl

/-- One outcome of an instruction. Loads and stores here have already succeeded. -/
inductive Effect where
  | unchanged
  | write (dst : Nat)
  | frame (writes : List Nat)
  | load (dst owner : Nat) (index : Arg)
  | store (owner : Nat) (index value : Arg)
  | unknown

/-- Only loads and stores add facts. Forgetting the carrier of a load
or the owner of a store removes every copy of the new cell first. -/
def Effect.apply (effect : Effect) (facts : Facts) : Facts :=
  match effect with
  | .unchanged => facts
  | .write dst => forget dst facts
  | .frame writes => facts.filter (Cell.retained (!writes.contains ·))
  | .load dst s i =>
    if s != dst && i.onRegister (· != dst) then remember dst facts ⟨s, i, .reg dst⟩ else forget dst facts
  | .store s i a => remember s facts ⟨s, i, a⟩
  | .unknown => []

/-- Propagate cell observations on the original edges of either machine. -/
@[specialize classify] def infer (graph : FlowGraph α) (classify : α → Effect) :=
  forward graph.size ([] : Facts) join (graph.transfer fun _ e => (classify e).apply)

def select (facts : Facts) (available : Arg → Bool) (s : Nat) (i : Arg) : Option Arg :=
  (facts.find? fun f => decide (f.owner = s ∧ f.index = i) && available f.value).map Cell.value

end Vive.Analysis.ForwardLoads
