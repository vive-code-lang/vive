-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Stack
import ViveProofs.Optimization.BitDemand.Machine

/-! A paired call moves the same slots, selects the same callee, and retains its parent descriptors for both possible exits. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open Reference
open Machine (Continuation)
open Vive.Core.BitDemand.Flow
variable {p : Checked} {t : Table} {root : String} {q : CheckedProc} {s v : Slots}
variable {ks ls : List Continuation}

abbrev Synchronized (r : Reads) (t : Table) (root : String) (p : Checked) (policy : RunPolicy)
    (q : CheckedProc) (pc : Nat) (s v : Slots) (ks ls : List Continuation) (m : Memory) :=
  Together (After p t root) (Machine.advance p policy ⟨q,pc,s⟩ ks m) (advance r p policy ⟨q,pc,v⟩ ls m)

private abbrev Prepared := Option (Slots × List (Nat × ByteView))

private inductive Entered (t : Table) (parent child : String) (args : List Nat) (y n : Nat) (s v : Slots) :
    Prepared → Prepared → Prop where
  | refused (same : Aligned (point t parent n) s v) : Entered t parent child args y n s v none none
  | start (actual : Aligned (point t child 0) a b) (saved : Aligned (held t parent y n) (moveArgs s args) (moveArgs v args)) :
      Entered t parent child args y n s v (some (a,views)) (some (b,views))

private theorem prepare (h : Aligned (required t name (.step (.call child types args wins) y n)) s v) :
    Together (Entered t name child args y n s v) (prepareCall s args wins) (prepareCall v args wins) := by
  cases wins with
  | nil =>
    rw [prepare_empty,prepare_empty]
    exact .ok (.start h.gather h.caller.park)
  | cons w ws =>
    have same : s = v := h.equal
    cases same
    refine .same (fun b => ?_) _
    cases b
    · exact .refused .same
    · exact .start .same .same

private theorem obtained (found : Machine.findProc p name = .ok q) : q ∈ p.procs ∧ q.decl.name = name := by
  unfold Machine.findProc at found
  split at found <;> cases found
  rename_i lookup
  have lookup : p.procs.find? (·.decl.name == name) = some q := by simpa using lookup
  exact ⟨List.mem_of_find?_eq_some lookup,by simpa using List.find?_some lookup⟩

theorem invoke (mem : q ∈ p.procs) (hit : q.code[pc]? = some (.step (.call child types args wins) y n))
    (h : Aligned (required t q.decl.name (.step (.call child types args wins) y n)) s v)
    (out : Restores t q.decl.name child args y n) (more : Stack p t root q.decl.name ks ls) :
    Synchronized r t root p policy q pc s v ks ls m := by
  simp only [Synchronized,advance,Machine.advance,hit,calls,↓reduceIte]
  apply (prepare h).bind
  intro _ _ entered
  cases entered with
  | refused eq => exact .ok (.next mem eq more)
  | start entry save =>
    dsimp only
    cases callee : Machine.findProc p child with
    | error e => exact .error
    | ok other =>
      obtain ⟨isMember,named⟩ := obtained callee
      cases named
      simp only [bind,Except.bind]
      split
      · exact .error
      · exact .ok (.next isMember (entry.entered other) (.push mem save out more))

theorem leave (hit : q.code[pc]? = some (.ret ok)) (h : Aligned (post t q.decl.name ok) s v)
    (stack : Stack p t root q.decl.name ks ls) : Synchronized r t root p policy q pc s v ks ls m := by
  simp only [Synchronized,advance,Machine.advance,hit]
  cases stack with
  | root => exact .ok (.stop (.returned h))
  | push mem saved out more => exact .ok (.next mem (resume saved h out _) more)

end ViveProofs.Optimization.BitDemand
