-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Destruction.Unwind
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Contexts

/-!
# Unwinding inert suspended frames

At a call to a potentially faulty worker, each live cell left in
the caller has a harmless representation under this check. This
allows the lexical fault outcome to give the complete final
memory directly from the supplier's own execution.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption

open Core Reference Marked
open Paths (Location Focus Event Walk Active Move)
open Provider (Incident Blocked Interrupted Interrupts)

variable {g : Checked} {ctx : Session g σ} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

private theorem held (live : Active p ctx a) : a.proc ∈ g.procs ∧ (p.definition a.proc.decl.name).isSome := by
  obtain ⟨member⟩ := live.checked
  have found := member.lookup
  rw [Checked.findProc?_eq] at found
  have eq := List.find?_some found
  refine ⟨List.mem_of_find?_eq_some found,?_⟩
  rw [beq_iff_eq.mp eq]
  cases e : p.definition a.name
  · have src := member.authored
    simp [Program.plan,Program.scripts,e] at src
  · rfl

private theorem cell {a : Location σ} (inert : InertContexts p g ctx.notes) (live : Active p ctx a)
    (fetch : a.proc.code[a.pc]? = some (.step (.call name ts args ws) y z)) (potential : name ∈ Typing.Faults.potential g)
    (i : Nat) (inside : i < a.slots.size) (retained : i ∉ args) : inertSlot g ctx.notes a.proc a.pc i := by
  obtain ⟨mem,src⟩ := held live
  have sites := inert _ mem src
  have at_ : (.step (.call name ts args ws) y z,a.pc) ∈ a.proc.code.toList.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simpa using fetch)
  have valid := List.all_eq_true.mp sites _ at_
  rw [Std.HashSet.mem_iff_contains] at potential
  simp only [inertSite,potential,Bool.not_true,Bool.false_or] at valid
  obtain ⟨_,physical⟩ := live.running.reached.active
  have width : a.slots.size = a.proc.decl.slots.length := by
    simpa [Typing.env] using physical.physical.size.trans physical.physical.width
  rw [width] at inside
  simpa [retained] using List.all_eq_true.mp valid i (List.mem_range.mpr inside)

private theorem savedValue {a : Location σ} (inert : InertContexts p g ctx.notes) (live : Active p ctx a)
    (fetch : a.proc.code[a.pc]? = some (.step (.call name ts args ws) y z)) (potential : name ∈ Typing.Faults.potential g)
    (hit : v ∈ (moveArgs a.slots args).toList.filterMap id) : ∀ m, Reference.release v m = m := by
  obtain ⟨_,mem,rfl⟩ := List.mem_filterMap.mp hit
  obtain ⟨i,inside,eq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList.mp mem)
  have at_ : (moveArgs a.slots args)[i]! = some v := by
    rw [getElem!_pos (moveArgs a.slots args) i inside]
    exact eq
  rw [Reference.moveArgs_value] at at_
  split at at_
  · contradiction
  rename_i retain
  rw [moveArgs_size] at inside
  have ok := cell inert live fetch potential i inside retain
  exact live.running.reached.harmless v at_ ok

private theorem dispose (vs : List Value) (each : ∀ v ∈ vs, ∀ m, Reference.release v m = m) (m : Memory) :
    vs.foldl (fun s v => Reference.release v s) m = m := by
  induction vs with
  | nil => rfl
  | cons v _ ih =>
    rw [List.foldl_cons,each v (.head _)]
    exact ih (fun x h => each x (.tail _ h))

private theorem same {a : Location σ} (inert : InertContexts p g ctx.notes) (live : Active p ctx a)
    (fetch : a.proc.code[a.pc]? = some (.step (.call name ts args ws) y z)) (potential : name ∈ Typing.Faults.potential g)
    (m : Memory) : Machine.unwindStack [a.frame.save args parents y z] m = m := by
  rw [Destruction.unwind_in_order]
  apply dispose
  intro v hit
  apply savedValue inert live fetch potential
  simpa [Destruction.unwindValues,Machine.Frame.save,Location.frame] using hit

private theorem At.inert (cut : At p ctx a origin ks) (live : Active p ctx a) (inert : InertContexts p g ctx.notes)
    (cause : origin.cause = .fault why) : origin.final ks = origin.mem := by
  cases cut with
  | native => cases cause
  | text => cases cause
  | item => cases cause
  | worker fetch _ found _ _ run =>
    cases cause
    have carried := (Provider.Interrupted.fault_iff.mp run).fault_potential found
    exact same inert live fetch carried _

theorem Explained.inertContexts (cut : Explained p ctx a events origin ks) (family : Family p g)
    (live : Active p ctx a) (valid : InertContexts p g ctx.notes) (cause : origin.cause = .fault why) :
    origin.final ks = origin.mem := by
  induction cut with
  | here stop => exact stop.inert live valid cause
  | quiet path _ ih => exact ih (live.advance path) cause
  | go move vis later ih =>
    have stable := ih (move.active family live vis) cause
    cases move with
    | reply => simpa [suspended] using stable
    | op => simpa [suspended] using stable
    | enter fetch prep found _ =>
      have ended := later.ended
      rw [cause] at ended
      have carried := (Provider.Interrupted.fault_iff.mp ended).fault_potential found
      unfold Origin.final
      rw [Incident.settle_append,← Origin.final,stable,suspended_enter fetch prep,cause]
      exact same valid live fetch carried _

theorem Explained.inert (cut : Explained p ctx a events origin ks) (family : Family p g)
    (live : Active p ctx a) (valid : InertCallers p g) (cause : origin.cause = .fault why) :
    origin.final ks = origin.mem :=
  cut.inertContexts family live valid.contexts cause

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption
