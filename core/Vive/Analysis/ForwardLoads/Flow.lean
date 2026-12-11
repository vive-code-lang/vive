-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow
import Vive.Core.IR.Word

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

@[inline] def keeps (stable : Nat → Bool) : Arg → Bool
  | .reg i => stable i
  | .lit _ => true

@[inline] def Cell.retained (stable : Nat → Bool) (c : Cell) :=
  stable c.owner && keeps stable c.index && keeps stable c.value

def forget (dst : Nat) (facts : Facts) := facts.filter (Cell.retained (· != dst))

/-- One outcome of an instruction. Loads and stores here have already succeeded. -/
inductive Effect where
  | unchanged
  | write (dst : Nat)
  | frame (writes : List Nat)
  | load (dst owner : Nat) (index : Arg)
  | store (owner : Nat) (index value : Arg)
  | unknown

def Effect.apply (effect : Effect) (facts : Facts) : Facts :=
  match effect with
  | .unchanged => facts
  | .write dst => forget dst facts
  | .frame writes => facts.filter (Cell.retained (!writes.contains ·))
  | .load dst s i =>
    let kept := forget dst facts
    if s != dst && keeps (· != dst) i then kept.insert ⟨s, i, .reg dst⟩ else kept
  | .store s i a => (forget s facts).insert ⟨s, i, a⟩
  | .unknown => []

/-- Propagate cell observations on the original edges of either machine. -/
@[specialize classify] def infer (graph : Array (List (Nat × α))) (classify : α → Effect) :=
  forward graph.size ([] : Facts) join fun pc facts =>
    (graph[pc]?.getD []).map fun (dst, e) => (dst, ((classify e).apply facts).take factLimit)

def select (facts : Facts) (available : Arg → Bool) (s : Nat) (i : Arg) : Option Arg :=
  (facts.find? fun f => decide (f.owner = s ∧ f.index = i) && available f.value).map Cell.value

end Vive.Analysis.ForwardLoads
