-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Routing

/-! # Selection of a subtree through nested joins

    Following one branch consumes the lowest bit of the tick. The
    corresponding visit runs with the original shared state, and
    reinstalls the result at exactly that path. An unselected live
    subtree stays intact while another worker takes its turn. -/
namespace ViveProofs.Concurrency.Fairness
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Compiler.Correspondence.Scheduling
open Routing (subtree clean)

def Picks (tick : Nat) : List Bool → Task → Prop
  | [], _ => True
  | false::path, .joining _ _ _ l r => turn tick l r = .child .left ∧ Picks (tick/2) path l
  | true::path, .joining _ _ _ l r => turn tick l r = .child .right ∧ Picks (tick/2) path r
  | _, _ => False

def place (next : Task) : List Bool → Task → Task
  | [],_ => next
  | false::path, .joining a f cut l r => .joining a f cut (place next path l) r
  | true::path, .joining a f cut l r => .joining a f cut l (place next path r)
  | _, t => t

theorem place_same (here : subtree path t = some child) : place child path t = t := by
  induction path generalizing t with
  | nil => cases here; rfl
  | cons b path ih =>
    cases t <;> try contradiction
    cases b <;> simp only [subtree,Bool.false_eq_true,↓reduceIte] at here <;> simp [place,ih here]

theorem at_place (here : subtree path t = some child) : subtree path (place next path t) = some next := by
  induction path generalizing t with
  | nil => rfl
  | cons b path ih =>
    cases t <;> try contradiction
    cases b <;> exact ih here

def restore (path : List Bool) (t : Task) (out : Task × σ) := (place out.1 path t,out.2)

def period (path : List Bool) := 2^path.length

theorem period_cons : period (b::path) = 2 * period path := Nat.pow_succ'

variable {σ : Type} {advance : Activation → σ → Result (Task × σ)} {s : σ}

/-- The equation also identifies errors that occur inside the selected subtree. -/
theorem Picks.visit (picked : Picks i path t) (here : subtree path t = some child) :
    Scheduler.visit advance i s t = (Scheduler.visit advance (i / period path) s child).map (restore path t) := by
  induction path generalizing i t with
  | nil =>
    cases here
    simp only [period,List.length_nil,Nat.pow_zero,Nat.div_one]
    cases Scheduler.visit advance i s child <;> rfl
  | cons bit path ih =>
    cases t <;> try contradiction
    rename_i a f cut l r
    rw [period_cons,←Nat.div_div_eq_div_mul]
    cases bit
    · have step := Branch.visit (b := ⟨a,f,cut,.left,r⟩) (advance := advance) (s := s) (child := l) picked.1
      rw [ih picked.2 here] at step
      cases h : Scheduler.visit advance (i / 2 / period path) s child <;> rw [h] at step <;> exact step
    · have step := Branch.visit (b := ⟨a,f,cut,.right,l⟩) (advance := advance) (s := s) (child := r) picked.1
      rw [ih picked.2 here] at step
      cases h : Scheduler.visit advance (i / 2 / period path) s child <;> rw [h] at step <;> exact step

theorem Picks.moved (picked : Picks i path t) (here : subtree path t = some child)
    (ran : Scheduler.visit advance i s t = .ok (u,z)) :
    ∃ next, Scheduler.visit advance (i / period path) s child = .ok (next,z) ∧
      u = place next path t ∧ subtree path u = some next := by
  rw [picked.visit here] at ran
  cases h : Scheduler.visit advance (i / period path) s child <;> simp only [h,Except.map] at ran
  · contradiction
  rename_i pair
  obtain ⟨_,_⟩ := pair
  cases ran
  exact ⟨_,rfl,rfl,at_place here⟩

theorem untouched (other : ¬ Picks i path t) (safe : clean t) (here : subtree path t = some child)
    (live : phase child = .live) (ran : Scheduler.visit advance i s t = .ok (u,z)) :
    subtree path u = some child := by
  induction path generalizing i t u with
  | nil => exact (other True.intro).elim
  | cons bit path ih =>
    cases t <;> try contradiction
    rename_i a f cut l r
    obtain ⟨side,chosen⟩ := Routing.chooses (tick := i) safe here live
    cases side
    · obtain ⟨_,rfl,step⟩ := Routing.moved ⟨a,f,cut,.left,r⟩ chosen ran
      cases bit
      · exact ih (fun pick => other ⟨chosen,pick⟩) safe.1 here step
      · exact here
    · obtain ⟨_,rfl,step⟩ := Routing.moved ⟨a,f,cut,.right,l⟩ chosen ran
      cases bit
      · exact here
      · exact ih (fun pick => other ⟨chosen,pick⟩) safe.2 here step

end ViveProofs.Concurrency.Fairness
