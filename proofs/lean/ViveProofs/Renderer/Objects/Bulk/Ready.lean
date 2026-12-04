-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Bulk.Worker
import Vive.C.Objects.Bulk.Job

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Bulk Machine

structure Position (p : Cycle c g) (j : Job) (s : Slots) (i : UInt64) : Prop where
  cursor : s[p.cursor]? = some (some (.number i))
  bound : s[p.bound]? = some (some (.number j.stop))
  src : s[p.src]? = some (some (.descriptor j.src))
  dst : s[p.dst]? = some (some (.descriptor j.dst))
  temp : p.temp < s.size

def Ready (p : Cycle c g) (base : Bases) (f : Frame) :=
  ∃ j : Job, j.width = g.width ∧ Position p j f.slots j.first ∧ (j.accepts base → j.Fits f.heap)

/-- A defined cold worker supplies live operands and resident byte ranges
    whenever it reaches the branch immediately after the fast entry. -/
def Safe (p : Cycle c g) (base : Bases) (f : Frame) :=
  (∀ n, Machine.execute c base n f ≠ .undefined) ∧
  ∀ n w, Machine.execute c base n f = .running w → w.label = g.header → Ready p base w

def Same (arity : Nat) (s t : Slots) := ∀ i < arity, s[i]? = t[i]?

inductive Together (arity : Nat) : Status → Status → Prop where
  | pending : Together arity (.running f) (.running g)
  | returned (same : Same arity s t) : Together arity (.returned ok s heap) (.returned ok t heap)

end ViveProofs.Renderer.Objects.Bulk
