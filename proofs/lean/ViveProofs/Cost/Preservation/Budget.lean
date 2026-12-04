-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Preservation.Bound
import ViveProofs.Cost.Preservation.Paths
import ViveProofs.Cost.Preservation.Sources

/-! Overall work in preservation planning, measured against call-argument occurrences and the longest body. -/
namespace ViveProofs.Cost.Preservation

open Vive.Core CallFrame

open Vive.Analysis.Reachable
open Worklist (weight degree growth)

private def next (lookup : Bodies) (x : Formal) : Result (List Formal) := .ok (children lookup x)

private theorem visits (lookup : Bodies) (xs : List Formal) :
    weight (degree (next lookup)) xs = (links lookup xs).length ∧
    weight (growth (next lookup)) xs ≤ (links lookup xs).length := by
  induction xs with
  | nil => exact ⟨rfl,Nat.le_refl 0⟩
  | cons x xs ih =>
    have same : (links lookup (x::xs)).length = (children lookup x).length + (links lookup xs).length := by simp [links]
    rw [same,Worklist.weight_cons,Worklist.weight_cons,ih.1]
    exact ⟨rfl,Nat.add_le_add (Nat.sub_le _ _) ih.2⟩

theorem Input.discovery (inputs : Input lookup needs rows) :
    ∃ work, ∃ found : CallFrame.discovery lookup needs = .ok work,
      Worklist.Bounded found (2 * (uses rows).length) (2 * (uses rows).length) := by
  obtain ⟨work,found⟩ := discoverable lookup needs (rows.map Prod.snd) (fun n code h=>List.mem_map.mpr ⟨_,inputs.inventory n code h,rfl⟩)
  have once := (reachableFromRoots_exact found).1
  have links_ := inputs.links_le once
  have start := inputs.size
  obtain ⟨w,measure,transfers,probes_,le,peak⟩ := Worklist.reader found
  obtain ⟨uses_,live_⟩ := visits lookup work
  change w.probes = needs.length + weight (degree (next lookup)) work at probes_
  change w.peak ≤ needs.length + weight (growth (next lookup)) work at peak
  exact ⟨work,found,w,measure,transfers,le,by omega,by omega⟩

/-- Bounds in terms of the input inventory. The count of control
    probes charges every pop and every surviving key in the terminal
    scan. Each charge is the count of an actual control traversal. -/
structure Budget (lookup : Bodies) (work : List Formal) (arity longest : Nat) (hs : History) (out : Plan) : Prop where
  formals : work.length ≤ arity
  forwards : (links lookup work).length ≤ arity
  queue : ∀ item ∈ hs, item.pending ≤ 2*arity
  parents : notifications (CallFrame.parents lookup work) hs ≤ 2*arity
  pops : hs.length ≤ 6*arity
  tests : (Preservation.tests hs out).length ≤ 8*arity
  probes : weight (membership lookup) (Preservation.tests hs out) ≤ 8*arity*(1 + 4*longest)

/-- The returned plan belongs to one measured, fallback-free run. -/
def Accounted (lookup : Bodies) (needs : List Formal) (a n : Nat) (out : Plan) :=
  ∃ work, ∃ ran : CallFrame.discovery lookup needs = .ok work, Worklist.Bounded ran (2*a) (2*a) ∧
    ∃ hs, ResultOf lookup work hs out ∧ Bound lookup work hs out ∧ Budget lookup work a n hs out

theorem Input.budget (h : Input lookup needs rows) :
    Accounted lookup needs (uses rows).length (longest rows) (inferFrom lookup needs) := by
  obtain ⟨work,found,scope⟩ := h.discovery
  have nodes := h.work_le found
  have edges := h.links_le (reachableFromRoots_exact found).1
  obtain ⟨hs,run,limit⟩ := bounded found
  have pops := limit.pops
  have inspected_ := limit.inspected
  have notify := limit.notifications
  have steps : hs.length + (inferFrom lookup needs).size ≤ 8 * (uses rows).length := by omega
  refine ⟨work,found,scope,hs,run,limit,nodes,edges,?_,by omega,by omega,?_,?_⟩
  · intro x mem
    have peak := limit.peak _ mem
    omega
  · rw [tests_count]
    exact steps
  exact Nat.le_trans (h.overall hs _) (Nat.mul_le_mul_right _ steps)

/-- The post-SSA plan for any input. Here A sums the lengths of
    actual-argument lists and N is the maximum number of instructions
    in a body, including calls in unreachable branches. -/
theorem inference (p : Checked) :
    Accounted (bodies p) (p.procs.flatMap fun q=>demands q.code) (uses (published p)).length (longest (published p)) (infer p) :=
  (emitted p).budget

/-- The plan used by admission, including partial resolution or a
    future failure in body checking. Costs concern the shared thunk’s
    value if forced. -/
theorem preparation (p : Program) (locals : List Proc) (scope : ProcedureScope) (ms : MethodTable) (deps : Admission.Imports) :
    let batch := Admission.prepareBodies p locals scope ms deps
    let xs := prepared batch
    Accounted (original ms xs) (xs.flatMap Admission.Body.needs) (uses (candidates xs)).length (longest (candidates xs))
      batch.framePlan.get :=
  (initial_plan ms analyzed).budget

end ViveProofs.Cost.Preservation
