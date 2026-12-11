-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow

/-! Relate the checker’s ordered queue to individual visits and recover
    the exact entry, history and snapshots on a successful pass. -/
namespace Vive.Core.Check
namespace Flow

open Analysis.Worklist

abbrev arrange (c : Config) := Ordered.prepend (priority c)

theorem arrange_perm (c : Config) (xs ys : List Edge) : (arrange c xs ys).Perm (xs ++ ys) :=
  Ordered.prepend_perm ..

def visit (c : Config) (summary : Summary α) :=
  Ordered.visit (priority c) (expand c summary)

/-- A successful visit either leaves the tables untouched or emits
    successors of the promoted state. The input table records the
    join before retirement and the observation records it afterwards. -/
theorem visit_iff (c : Config) (summary : Summary α) (pc : Nat) (incoming : Payload) (rest : List Edge)
    (seen : Array (Option Live)) (snapshots : Array (Option α)) (pending : List Edge) (out : Tables α) :
    visit c summary (pc,incoming) rest (seen,snapshots) = .ok (pending,out) ↔
      (enter c pc seen[pc]! incoming = .ok none ∧ rest = pending ∧ (seen,snapshots) = out) ∨
      ∃ joined, enter c pc seen[pc]! incoming = .ok (some joined) ∧
        let current := promote c c.code[pc]! joined
        (∃ more, emit c pc current [] = .ok more ∧ arrange c more rest = pending) ∧
          (if retains c pc then seen.set! pc (some joined.live) else seen,
            snapshots.set! pc (some (summary pc current.live current.occupancy current.cleanup))) = out := by
  unfold visit Ordered.visit expand
  cases h : enter c pc seen[pc]! incoming with
  | error _ => simp [h,bind,Except.bind]
  | ok value =>
    cases value with
    | none => simp [Ordered.prepend,h,bind,Except.bind,pure,Except.pure]
    | some joined =>
      cases e : emit c pc (promote c c.code[pc]! joined) [] <;>
        simp [arrange,h,e,bind,Except.bind,pure,Except.pure]

theorem dispatch_eq (c : Config) (summary : Summary α) (first) (state) :
    Ordered.run (priority c) first state (expand c summary) =
    Analysis.Worklist.run [first] state (visit c summary) := Ordered.run_eq _

/-- The table preserves every priority, including out-of-range queries. -/
private theorem indexed_eq (c : Config) :
    (fun e : Edge => (c.code.mapIdx c.rank)[e.1]?.getD (priority c e)) = priority c := by
  funext e
  rw [Array.getElem?_mapIdx]
  cases ins : c.code[e.1]? <;> simp [priority,getElem!_def,ins]

/-- Worklist clients use the entry declared by the procedure. The
    scope's choice of name index does not change that entry. -/
theorem walkStates_run :
    walkStates p d code quiet plan summary materialize = (do
      let slots := d.slots.toArray
      let entry ← slots.mapM (entrySlot d)
      let c := setup p d code slots quiet plan materialize
      Analysis.Worklist.run [initial c entry] (empty code.size) (visit c summary)) := by
  simp only [walkStates,indexed_eq,ite_self,dispatch_eq]
  rfl

/-- A successful source pass gives the exact initial inputs and a
    derivation of every popped edge, in order. Both the memoized
    inputs and the snapshots are those returned by the visitor. -/
theorem walkStates_iff :
    walkStates p d code quiet plan summary materialize = .ok out ↔
    let slots := d.slots.toArray
    let c := setup p d code slots quiet plan materialize
    ∃ entry history, slots.mapM (entrySlot d) = .ok entry ∧
      Analysis.Worklist.Run (visit c summary) [initial c entry] (empty code.size) history (.ok out) := by
  rw [walkStates_run]
  cases h : d.slots.toArray.mapM (entrySlot d) <;>
    simp [h,bind,Except.bind,Analysis.Worklist.accepts_iff]

end Flow

/-- Recover the exact worklist result whose summaries supply the output masks. -/
theorem flow_iff :
    flow p d code quiet plan = .ok report ↔
      ∃ rows, Flow.walkStates p d code quiet plan (Flow.capture d.args.length code (Flow.conditions d)) false =
        .ok rows ∧ Flow.report d rows.2 = report := by
  unfold flow
  cases eq : Flow.walkStates p d code quiet plan (Flow.capture d.args.length code (Flow.conditions d)) false <;>
    simp [eq,bind,Except.bind,pure,Except.pure]

end Vive.Core.Check
