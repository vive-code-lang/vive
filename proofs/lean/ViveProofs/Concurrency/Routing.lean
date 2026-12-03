-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Recording
import Vive.Core.Reference.Interleaving.Activations

/-! Locate one active worker through nested joins. An unrelated turn
    keeps its full activation, while its own turn runs the ordinary
    handler with the shared world. The recorded action has the same
    path as that turn. -/
namespace ViveProofs.Concurrency.Routing
open Vive.Core Reference
open Vive.Compiler.Correspondence.Scheduling
open Scheduler (Activation Task)

def subtree : List Bool → Task → Option Task
  | [],t => some t
  | b::path,.joining _ _ _ l r => subtree path (if b then r else l)
  | _,_ => none

def label : List Bool → Action → Option Action
  | [],a => some a
  | false::path,.inside .left a | true::path,.inside .right a => label path a
  | _,_ => none

def read : List Bool → Snapshot → Option Worker
  | [],.active a => some a
  | b::path,.joining _ _ _ _ l r => read path (if b then r else l)
  | _,_ => none

theorem read_snapshot (h : subtree path t = some (.active a)) : read path (snapshot t) = some (worker a) := by
  induction path generalizing t with
  | nil => cases h; rfl
  | cons b path ih =>
    cases t
    case joining => cases b <;> exact ih h
    all_goals simp [subtree] at h

def clean : Task → Prop
  | .returned (.fault _) .. => False
  | .joining _ _ _ l r => clean l ∧ clean r
  | _ => True

theorem activeTree (h : Interleaving.Hosted.Visits src p names policy q args t) : clean t := by
  induction h with
  | active | done => trivial
  | joining _ _ _ _ _ _ l r => exact ⟨l,r⟩

theorem onPath (h : subtree path t = some child) (live : phase child = .live) : phase t = .live := by
  cases path
  · cases h; exact live
  cases t <;> first | rfl | contradiction

theorem nonfault (alive : clean t) : phase t ≠ .fault := by
  cases t <;> try (intro bad; contradiction)
  rename_i stop _ _
  cases stop <;> intro bad <;> contradiction

theorem chooses {caller : Activation} (lives : clean (.joining caller site cut l r))
    (child : subtree (bit::path) (.joining caller site cut l r) = some t) (live : phase t = .live) :
    ∃ side, turn tick l r = .child side := by
  have either : phase l = .live ∨ phase r = .live := by
    cases bit <;> first | exact .inl (onPath child live) | exact .inr (onPath child live)
  have lm := nonfault lives.1
  have rm := nonfault lives.2
  unfold turn
  cases x : phase l <;> cases y : phase r <;> first | exact ⟨_,rfl⟩ | simp_all

theorem moved (b : Branch) (sel : b.selected tick t)
    (ran : Scheduler.visit advance tick w (b.place t) = .ok (u,v)) :
    ∃ child, u = b.place child ∧ Scheduler.visit advance (tick/2) w t = .ok (child,v) := by
  rw [Branch.visit sel] at ran
  cases took : Scheduler.visit advance (tick/2) w t <;> simp only [took,Except.map] at ran
  · contradiction
  rename_i pair
  obtain ⟨_,_⟩ := pair
  cases ran
  exact ⟨_,rfl,rfl⟩

private theorem pathLeft (a : Option Action) (b : Bool) :
    (a.map (.inside .left)).bind (label (b::path)) = if b then none else a.bind (label path) := by
  cases a <;> cases b <;> rfl

private theorem pathRight (a : Option Action) (b : Bool) :
    (a.map (.inside .right)).bind (label (b::path)) = if b then a.bind (label path) else none := by
  cases a <;> cases b <;> rfl

/-- A turn selecting the tracked leaf uses its current input world.
    A sibling's turn can change that world while the leaf is parked. -/
theorem route {advance : Activation → σ → Result (Task × σ)} (safe : clean t)
    (where_ : subtree path t = some (.active a)) (ran : Scheduler.visit advance tick w t = .ok (u,v)) :
    (subtree path u = some (.active a) ∧ (action tick t).bind (label path) = none) ∨
      ∃ child, subtree path u = some child ∧ advance a w = .ok (child,v) ∧
        (action tick t).bind (label path) = operation a := by
  induction path generalizing tick t u with
  | nil =>
    cases where_
    refine .inr ⟨u,rfl,ran,?_⟩
    change (operation a).bind (label []) = operation a
    cases operation a <;> rfl
  | cons bit path ih =>
    cases t <;> try (simp [subtree] at where_ <;> contradiction)
    rename_i caller site cut l r
    obtain ⟨side,chosen⟩ := chooses (tick := tick) safe where_ rfl
    simp only [action,chosen]
    cases side
    · obtain ⟨child,rfl,step⟩ := moved ⟨caller,site,cut,.left,r⟩ chosen ran
      rw [pathLeft]
      cases bit
      · exact ih safe.1 where_ step
      · exact .inl ⟨where_,rfl⟩
    · obtain ⟨child,rfl,step⟩ := moved ⟨caller,site,cut,.right,l⟩ chosen ran
      rw [pathRight]
      cases bit
      · exact .inl ⟨where_,rfl⟩
      · exact ih safe.2 where_ step

end ViveProofs.Concurrency.Routing
