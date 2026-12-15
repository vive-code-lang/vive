-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Scalar.Agenda
import ViveProofs.Inputs.Flow

/-! The declared arities cover a graph of valid formal positions.
    On that graph the compiler's bounded scalar traversal visits
    exactly the reachable positions, including method alternatives. -/
namespace ViveProofs.Inputs.Scalar
open Vive.Core
open ScalarInputs (Formal forwardingPlan)
open Vive.Analysis.Reachable

def Position (g : Checked) (j : Formal) := ∃ q, g.findProc? j.1 = some q ∧ j.2 < q.decl.args.length

def positions (qs : List CheckedProc) := qs.flatMap fun q => (List.range q.decl.args.length).map (q.decl.name,·)

private theorem length (qs : List CheckedProc) (s : Nat) :
    s + (positions qs).length = qs.foldl (fun n q => n + q.decl.args.length) s := by
  induction qs generalizing s with
  | nil => simp [positions]
  | cons q tail ih =>
    rw [List.foldl_cons,←ih]
    simp [positions,Nat.add_assoc]

theorem capacity (g : Checked) : (positions g.procs).length = Capacity g := by
  simpa [Capacity] using length g.procs 0

theorem Position.member (m : Position g k) : k ∈ positions g.procs := by
  obtain ⟨q,hit,bound⟩ := m
  rw [Checked.findProc?_eq] at hit
  exact List.mem_flatMap.mpr ⟨q,List.mem_of_find?_eq_some hit,List.mem_map.mpr
    ⟨k.2,List.mem_range.mpr bound,Prod.ext (eq_of_beq (List.find?_some (p := fun x : CheckedProc => x.decl.name == k.1) hit)) rfl⟩⟩

/-- The budget for a declared position suffices to visit the root. -/
theorem Position.first (m : Position g k) (next : Formal → List Formal) :
    k ∈ (ScalarInputs.Frontier.walk next (Capacity g) ([k],.ofList [k]) []).1 := by
  have retain (n q s) : s ⊆ (ScalarInputs.Frontier.walk next n q s).1 := by
    induction n generalizing q s with
    | zero => exact fun {_} x => x
    | succ n ih =>
      obtain ⟨todo,known⟩ := q
      cases todo with
      | nil => exact fun {_} x => x
      | cons j xs => exact fun {_} x => ih _ _ (List.mem_cons_of_mem j x)
  have pos := List.length_pos_of_mem m.member
  rw [capacity] at pos
  cases h : Capacity g with
  | zero => omega
  | succ n => rw [ScalarInputs.Frontier.walk]; exact retain _ _ _ (.head _)

theorem Position.visited (m : Position g k) : k ∈ forwardingPlan g k := m.first _

def Walk (edges : Formal → List Formal) (r j : Formal) := Reach [r] (fun k => .ok (edges k)) j

def Traversal (g : Checked) := Walk (children g)

theorem Traversal.next (reach : Traversal g r k) (m : j ∈ children g k) : Traversal g r j := .step reach rfl m

def WellFormed (g : Checked) (r : Formal) := ∀ j, Traversal g r j → Position g j

theorem walkPositions (wf : ∀ j, Walk edges r j → Position g j) :
    k ∈ (ScalarInputs.Frontier.walk edges (Capacity g) ([r],.ofList [r]) []).1 ↔ Walk edges r k := by
  classical
  let pool := (positions g.procs).filter (fun t => decide (Walk edges r t))
  have limit : pool.length ≤ Capacity g := (capacity g) ▸ List.length_filter_le _ _
  have mem (j) : j ∈ pool ↔ Walk edges r j := by
    simp only [pool,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨(wf _ m).member,m⟩⟩
  have root : r ∈ pool := (mem _).mpr (.root (by simp))
  have closed : ClosedUnder edges pool := fun i m _ hit => (mem _).mpr (.step ((mem _).mp m) rfl hit)
  obtain ⟨initial,sub,step⟩ := walkWithin pool limit root closed
  refine ⟨fun m => (mem _).mp (sub m),?_⟩
  intro m
  induction m with
  | root here => rw [List.mem_singleton.mp here]; exact initial
  | step _ read call_ ih => cases read; exact step _ ih call_

theorem plan (wf : WellFormed g r) : k ∈ forwardingPlan g r ↔ Traversal g r k :=
  walkPositions wf

theorem Traversal.flow {g : Checked} (simple : g.methods = []) : Traversal g r k ↔ Flow g r k := by
  constructor
  · intro m
    induction m with
    | root here => rw [List.mem_singleton.mp here]; exact .root
    | step _ read call_ ih =>
      cases read
      rcases (forwards _).mp call_ with ⟨_,a,_⟩|⟨q,found,step⟩
      · simp [ScalarInputs.specializations,simple,List.lookup] at a
      · exact .pass ih found step
  · intro m
    induction m with
    | root => exact .root (by simp)
    | pass _ read site ih => exact ih.next ((forwards _).mpr (.inr ⟨_,read,site⟩))

theorem Position.indexed {g : Checked} (r : Formal) (wf : WellFormed g r) :
    k ∈ forwardingPlan g r (.indexed g) ↔ Traversal g r k := by rw [Scalar.indexed,plan wf]

end ViveProofs.Inputs.Scalar
