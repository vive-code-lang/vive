-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.ModuleGraph.Traversal
import ViveProofs.Parser.Capture.Termination

/-! Captured graph reconstruction, from the first requested label to
    the final traversal state. Each state transition represents one
    open, share, close, or final completion. -/
namespace ViveProofs.Parser.Capture
open Vive.Surface.ModuleGraph.Traversal (loop ReadState initial captured)
open Declarations (except_bind_ok)
open Lean.Order
open scoped Vive.Analysis.ResultOrder
open Vive.Surface (ModuleCapture ModuleGraph)
open Vive.Surface.ModuleGraph (restore)

inductive Walk (r : α → ForInStep α → Prop) : α → α → Prop
  | stop (done : r x (.done y)) : Walk r x y
  | step (next : r x (.yield y)) (rest : Walk r y z) : Walk r x z

private theorem loop_sound (f : α → Except String (ForInStep α)) :
    ∀ x z, loop f x = .ok z → Walk (fun x y => f x = .ok y) x z := by
  let valid := fun x (res : Except String α) => ∀ z, res = .ok z → Walk (fun x y => f x = .ok y) x z
  apply Vive.Surface.ModuleGraph.Traversal.loop.fixpoint_induct f (fun k => ∀ x, valid x (k x))
    (admissible_pi_apply valid (by intro x; apply admissible_flatOrder; intro _ e; cases e))
  intro k ih x z hit
  obtain ⟨step,at_,rest⟩ := (except_bind_ok _ _).mp hit
  cases step with
  | done v => cases rest; exact .stop at_
  | yield v => exact .step at_ (ih v z rest)

theorem loop_iff (r : α → ForInStep α → Prop) (same : ∀ x y, f x = .ok y ↔ r x y) :
    loop f x = .ok z ↔ Walk r x z := by
  constructor
  · intro h
    have trace := loop_sound f x z h
    clear h
    induction trace with
    | stop done => exact .stop ((same _ _).mp done)
    | step next _ ih => exact .step ((same _ _).mp next) ih
  · intro trace
    induction trace with
    | stop done => rw [loop,(same _ _).mpr done]; rfl
    | step next _ ih => rw [loop,(same _ _).mpr next]; exact ih

inductive Reachable (c : ModuleCapture) (docs : Documents) : ReadState → Prop
  | root : Reachable c docs (initial c.entry)
  | after (prior : Reachable c docs s) (change_ : Transition c docs s (.yield t)) : Reachable c docs t

theorem Reachable.extend (h : Reachable c docs s) (trace : Walk (Transition c docs) s t) :
    Reachable c docs t ∧ t.pending = [] := by
  induction trace with
  | stop done => cases done; exact ⟨h,by assumption⟩
  | step next _ ih => exact ih (.after h next)

theorem Reachable.fromRoot (h : Reachable c docs s) (trace : Walk (Transition c docs) s t) :
    Walk (Transition c docs) (initial c.entry) t := by
  induction h with
  | root => exact trace
  | after _ move ih => exact ih (.step move trace)

/-- A finite, source-ordered traversal of the captured documents. -/
def Closure (c : ModuleCapture) (docs : Documents) (graph : ModuleGraph) :=
  ∃ s, Walk (Transition c docs) (initial c.entry) s ∧ s.graph = graph

theorem restore_iff : restore c docs = .ok graph ↔ Closure c docs graph := by
  change (loop (Vive.Surface.ModuleGraph.Traversal.advance (captured c docs)) (initial c.entry) >>= fun s => pure s.graph)
      = .ok graph ↔ _
  simp only [Closure,except_bind_ok,loop_iff (Transition c docs) (fun _ _ => transition_iff),pure,Except.pure,Except.ok.injEq]

theorem Closure.unique (x : Closure c docs a) (y : Closure c docs b) : a = b :=
  Except.ok.inj ((restore_iff.mpr x).symm.trans (restore_iff.mpr y))

theorem closure_iff : Closure c docs g ↔ ∃ s, Reachable c docs s ∧ s.pending = [] ∧ s.graph = g := by
  constructor
  · rintro ⟨s,all,eq⟩
    obtain ⟨reach,done⟩ := Reachable.root.extend all
    exact ⟨s,reach,done,eq⟩
  · rintro ⟨s,reach,done,eq⟩
    exact ⟨s,reach.fromRoot (.stop (.finish done)),eq⟩

end ViveProofs.Parser.Capture
