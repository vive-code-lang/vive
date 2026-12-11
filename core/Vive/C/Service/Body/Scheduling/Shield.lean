-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Frozen
import Vive.C.Service.Body.Scheduling.Edges
import Vive.C.Service.Body.Scheduling.Failure
import Vive.C.Service.Body.Scheduling.Publishing.Checks

/-!
# Protection at every parsed worker turn

Check separation and waiter counts in the incoming state. Then
check the parked peers, publication and required launch against
each successor from a single traversal of the selected effects.
-/
namespace Vive.C.Service.Body.Scheduling

def Shield (defs : Definitions) (s : State) (started := true) :=
  ∀ cfg i t, (step defs i started s).run cfg = some t → ∀ p ∈ s.1.peers i, p.Frozen s.2 t.2

/-- A checker chooses both the scheduling boundary and whether to
    establish sibling separation at every reached prefix. -/
structure Profile where
  granularity : Granularity := .label
  separate : Bool := false
  deriving DecidableEq, Repr

def Profile.fine : Profile := ⟨.effect,true⟩

namespace Profile

private def guard (p : Profile) (s : State) :=
  Inventory.check s.2 s.1 && (p.granularity == .label || decide (Publishing.Legal s))

private def protects (p : Profile) (s : State) (i : Nat) (t : State) :=
  (s.1.peers i).all (·.intact s.2 t.2) &&
    (p.granularity == .label || decide (Publishing.Follows s (Publishing.mark s i) t))

private def validTurn (p : Profile) (s : State) (i : Nat) (b : Bool) (t : State) :=
  (!p.separate || p.protects s i t) &&
    Failure.halted t == (Failure.halted s || Failure.refused s (i,b))

def secure (p : Profile) (defs : Definitions) (s : State) (started := true) :=
  !p.separate || (p.guard s && Edges.inspect (fun i _ => .fixed (p.protects s i)) defs s started)

private theorem same_start {p : Profile} (i : Nat) :
    p.validTurn s i (s.1.representativeStart b) = p.validTurn s i b := by
  funext t
  cases ready : s.1.mayStart
  · simp only [validTurn,Failure.no_creation ready]
  · simp only [Task.representativeStart,ready,if_true]

def independent (p : Profile) (predicate : State → Bool) : Monitor where
  finish s := Failure.halted s || predicate s
  before s := !p.separate || p.guard s
  turn s i b e := Edges.answers s (.fixed (p.validTurn s i b)) e

def observing (p : Profile) (defs : Definitions) (predicate : State → Bool) (how : Starts := true) : Goal :=
  match how with
  | .fixed b => ⟨predicate,fun s => p.secure defs s b⟩
  | .either => (p.independent predicate).goal defs

/-- Check a profile against the turns already collected for this node. -/
def checks (p : Profile) (predicate : State → Bool) (how : Starts) (node : Node) :=
  let s := node.state
  match how with
  | .fixed _ => !p.separate || (p.guard s &&
      Edges.selected node (fun i _ => Edges.answers s (.fixed (p.protects s i))))
  | .either => (p.independent predicate).checks node

theorem checks_eq (p : Profile) (predicate : State → Bool) (how : Starts) (s : State) :
    p.checks predicate how (Node.ofState defs how s) = (p.observing defs predicate how).always s := by
  cases how
  · simp only [checks,Edges.selected_fixed]
    rfl
  · exact Monitor.checks_eq _ _

theorem creation {p : Profile} (ok : (p.observing defs predicate .either).always s) (b : Bool) :
    p.secure defs s b ∧ Failure.Rule defs s b := by
  obtain ⟨guarded,starts⟩ := Bool.and_eq_true_iff.mp ok
  have checked : Edges.inspect (fun i b => .fixed (p.validTurn s i b)) defs s b := by
    simpa only [Edges.visitEach,independent,Edges.inspect,Edges.answers,visit_start,same_start] using Task.checked_start starts b
  constructor
  · cases separate : p.separate
    · simp [secure,separate]
    · simp only [independent,secure,separate,Bool.not_true,Bool.false_or,Bool.and_eq_true] at guarded ⊢
      refine ⟨guarded,Edges.weaken ?_ checked⟩
      intro i t ok
      simpa only [separate,Bool.not_true,Bool.false_or] using (Bool.and_eq_true_iff.mp ok).1
  · intro cfg i t ran
    obtain ⟨j,_,path,hit⟩ := Edges.visited checked ran
    have early := (Bool.and_eq_true_iff.mp hit).2
    simpa only [Failure.refused,path,Edges.Check.run] using of_decide_eq_true early

private theorem preserved {p : Profile} (wanted : p.separate) (safe : p.secure defs s b) :
    p.guard s ∧ ∀ cfg i t, (step defs i b s).run cfg = some t → p.protects s i t := by
  simp only [secure,wanted,Bool.not_true,Bool.false_or,Bool.and_eq_true] at safe
  refine ⟨safe.1,fun cfg i t ran => ?_⟩
  obtain ⟨_,peers,path,hit⟩ := Edges.visited safe.2 ran
  simpa only [Edges.Check.run,protects,peers,Publishing.mark,path] using hit

theorem storage {p : Profile} (wanted : p.separate) (safe : p.secure defs s b) :
    Inventory.Separated s.2 s.1 ∧ Shield defs s b := by
  obtain ⟨guarded,steps⟩ := preserved wanted safe
  refine ⟨Inventory.sound (Bool.and_eq_true_iff.mp guarded).1,fun cfg i t ran peer parked => ?_⟩
  exact Peer.sound (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (steps cfg i t ran)).1 peer parked)

theorem checked (ok : fine.secure defs s b) : Publishing.Checked defs s b := by
  obtain ⟨guarded,steps⟩ := preserved rfl ok
  refine ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp guarded).2,fun cfg i t ran => ?_⟩
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (steps cfg i t ran)).2

end Profile

end Vive.C.Service.Body.Scheduling
