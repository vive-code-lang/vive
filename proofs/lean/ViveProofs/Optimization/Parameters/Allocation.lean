-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Parameters.Sources
import Vive.Core.SSA.Build
import Vive.Core.Check.Origin
import ViveProofs.Optimization.BitDemand.Worklist.Uses

namespace ViveProofs.Optimization.Parameters
open Vive.Core SSA

open SSA.WordFacts (Context contextOf)

private theorem indexed {k : SSA.Value} (xs : List Parameter) (t : Parameter.Index)
    (hit : (xs.foldl Parameter.Index.insert t).byValue[k]? = some p) :
    t.byValue[k]? = some p ∨ p ∈ xs := by
  induction xs generalizing t with
  | nil => exact .inl hit
  | cons x rest ih =>
    rcases ih (t.insert x) hit with prior | found
    · change (t.byValue.insert x.value x)[k]? = some p at prior
      rw [Std.HashMap.getElem?_insert] at prior
      split at prior
      · cases Option.some.inj prior
        exact .inr (.head _)
      · exact .inl prior
    · exact .inr (.tail _ found)

def InContext (c : Context) := ∀ (k : SSA.Value) p, c.params[k]? = some p → p.Built

theorem context (q : CheckedProc) (built_ : q.graph.Generated) (fs : Array (Option UInt64)) : InContext (contextOf q fs) := by
  intro k p found
  change q.graph.joins.get.byValue[k]? = some p at found
  rw [q.graph.joins_eq] at found
  unfold Parameter.Index.build at found
  split at found
  · simp at found
  rw [← Array.foldl_toList] at found
  rcases indexed _ _ found with empty | mem
  · simp at empty
  exact built_ p (Array.mem_toList.mp mem)

def All (g : Checked) := ∀ q ∈ g.procs, q.graph.Generated

theorem issued {o : Admission.Origin} (ok : o.Produces p concrete excluded checked) : All checked := by
  intro q mem
  obtain ⟨_,_,_,_,f⟩ := ok.frame mem
  rw [f.graph]
  exact generated _ _ _ _

/-- At an actual join, every edge-specific source gets all the bits
requested of the joined result. The solver may use the compact
input list, including in multiway and backedge joins. -/
theorem demand (ready : InContext c) (closed : BitDemand.Worklist.Closed c d s) (at_ : c.params[SSA.Value.param pc home]? = some p)
    (edge : (e,v) ∈ p.incoming) :
    BitDemand.Within (BitDemand.Worklist.mask d (.param pc home)) (BitDemand.Worklist.taken d v) :=
  closed.param at_ (built (ready _ _ at_) _ _ edge)

end ViveProofs.Optimization.Parameters
