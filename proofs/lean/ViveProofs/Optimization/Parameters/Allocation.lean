-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Parameters.Sources
import Vive.Core.SSA.Build
import Vive.Core.Check.Origin
import ViveProofs.Optimization.BitDemand.Worklist.Uses

namespace ViveProofs.Optimization.Parameters
open Vive.Core SSA

open SSA.WordFacts (Context contextOf)

private theorem listed {k : SSA.Value} {m : Std.HashMap SSA.Value Parameter} (xs : List (SSA.Value × Parameter))
    (read : (m.insertMany xs)[k]? = some p) : m[k]? = some p ∨ (k,p) ∈ xs := by
  induction xs generalizing m with
  | nil => exact .inl read
  | cons x xs ih =>
    obtain ⟨n,v⟩ := x
    rw [Std.HashMap.insertMany_cons] at read
    rcases ih read with prev | hit
    · rw [Std.HashMap.getElem?_insert] at prev
      split at prev
      · rename_i eq
        cases eq_of_beq eq
        cases Option.some.inj prev
        exact .inr (.head _)
      · exact .inl prev
    · exact .inr (.tail _ hit)

private theorem source {xs : List (SSA.Value × Parameter)} {k : SSA.Value}
    (hit : (Std.HashMap.ofList xs)[k]? = some p) : (k,p) ∈ xs := by
  rcases listed (m := {}) xs hit with no | seen
  · simp at no
  · exact seen

def InContext (c : Context) := ∀ (k : SSA.Value) p, c.params[k]? = some p → p.Built

theorem context (q : CheckedProc) (built_ : q.graph.Generated) (fs : Array (Option UInt64)) : InContext (contextOf q fs) := by
  intro k p found
  have mem : (k,p) ∈ q.graph.parameters.toList.map (fun x => (x.value,x)) := source found
  obtain ⟨q',seen,eq⟩ := List.mem_map.mp mem
  rw [←(Prod.mk.inj eq).2]
  exact built_ q' (Array.mem_toList.mp seen)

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
