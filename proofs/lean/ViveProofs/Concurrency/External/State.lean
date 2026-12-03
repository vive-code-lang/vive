-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.External.Visit
import Vive.Core.Reference.Interleaving.Runnable.Certificate

/-! An arbitrary finite list of proposed replies lets the global
    progress lemmas establish a local transition property. Playing
    any suffix after an internal step preserves readiness. At a
    typed request we can prepend any permitted answer to the suffix. -/
namespace ViveProofs.Concurrency.External
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

abbrev State (σ : Type) := World × σ
abbrev Admission := Nat → Activation → Bool
abbrev Rule (σ : Type) := Request → σ → Answer → σ → Prop

structure Session (σ : Type) where
  program : Checked
  names : List String
  cfg : RunOptions
  policy : RunPolicy
  admit : Admission
  permits : Rule σ

variable {σ : Type} {x : Session σ} {s : State σ}

abbrev Session.run (e : Session σ) (d : Driver σ) (t : Task) (s : State σ) (ticks : List Nat) :=
  Hosted.run d e.program e.cfg e.policy t s ticks e.admit
abbrev Session.step (e : Session σ) (d : Driver σ) (i : Nat) (t : Task) (s : State σ) :=
  Hosted.step d e.program e.cfg e.policy i s t (e.admit i)
abbrev Session.inspect (e : Session σ) (i : Nat) (t : Task) (w : World) :=
  External.inspect e.program e.cfg e.policy i w t (e.admit i)
abbrev Session.uses (e : Session σ) (i : Nat) := Uses e.program e.cfg e.policy i (e.admit i)
abbrev Session.internal (e : Session σ) (i : Nat) := Internal e.program e.cfg e.policy i (e.admit i)

abbrev Script (σ : Type) := List (Answer × σ)
abbrev Replay (σ : Type) := σ × Script σ

open Classical in
/-- A mathematical driver used to specialize the progress theorem. -/
noncomputable def play (e : Session σ) (r : Request) (s : Replay σ) : Result (Answer × Replay σ) :=
  if r.typed e.program e.names then
    match s.2 with
    | [] => .ok (none,s)
    | (val,next)::rest => if e.permits r s.1 val next then .ok (val,next,rest) else .ok (none,s)
  else .error "untyped request"

noncomputable def player (e : Session σ) : Driver (Replay σ) := fun d args mem state => play e ⟨d,args,mem⟩ state

def Silent (x : Session σ) := ∀ r host, x.permits r host none host

theorem permitted (silent : Silent x) (ran : play x r before = .ok (ans,after)) :
    x.permits r before.1 ans after.1 := by
  unfold play at ran
  split at ran <;> try contradiction
  split at ran
  · cases ran; exact silent _ _
  · split at ran <;> cases ran <;> first | assumption | exact silent _ _

theorem accepts (e : Session σ) : Runnable.Accepts e.program e.names (player e) := by
  intro q known native args typed mem state
  have call : (Request.mk q.decl args mem).typed e.program e.names := ⟨q,known,native,rfl,typed⟩
  simp only [player,play,if_pos call]
  split <;> first | rfl | (split <;> rfl)

theorem answers (silent : Silent x) (allowed : ∀ r u v z, x.permits r u v z → r.valid x.program v) :
    Hosted.Respondent x.program x.names (player x) := by
  intro _ _ _ _ _ _ _ _ _ _ ran _
  exact allowed _ _ _ _ (permitted silent ran) _ rfl

def Valid (e : Session σ) (task : Task) (s : State σ) :=
  ∀ suffix, Runnable.Throughout e.program e.cfg e.policy (player e) task s.1 (s.2,suffix) e.admit

private theorem data (h : Runnable.Data p cfg policy a w driver host instr) : Runnable.Data p cfg policy a w listen none instr := by
  cases h with
  | fork plan left right => exact .fork plan left right
  | call found valid _ => exact .call found valid (fun _ _ _ _ => rfl)
  | protocol arg => exact .protocol arg
  | bank runs => exact .bank runs
  | primitive op runs => exact .primitive op runs
  | choice => exact .choice
  | jump => exact .jump
  | ret => exact .ret
  | fault => exact .fault

theorem Valid.inspect (h : Valid x t s) (i : Nat) : ∃ out, x.inspect i t s.1 = .ok out := by
  have ready := h [] [] _ _ _ rfl
  have probe : Runnable.Available x.program x.cfg x.policy listen t s.1 none := by
    refine ⟨ready.1,fun path a here => ?_⟩
    obtain ⟨ins,site,ok⟩ := ready.2 path a here
    exact ⟨ins,site,data ok⟩
  exact Runnable.result probe.step

theorem Valid.typed (h : Valid x t s) (call : x.uses i t s.1 r k) : r.typed x.program x.names := by
  have ok := (h [] [] _ _ _ rfl).step (tick := i) (allow := x.admit i)
  rw [call] at ok
  apply Classical.byContradiction
  intro no
  simp [Request.reply,player,play,no,Except.map,Except.isOk,Except.toBool] at ok

private theorem Valid.after (h : Valid x t s)
    (apply_ : ∀ rest, ∃ prior,
      Hosted.step (player x) x.program x.cfg x.policy i (s.1,s.2,prior) t (x.admit i) = .ok (u,v.1,v.2,rest)) :
    Valid x u v := by
  intro rest ticks a w final run
  obtain ⟨prior,one⟩ := apply_ rest
  exact h prior (i::ticks) _ _ _ (by rw [Hosted.run,one]; exact run)

theorem Valid.internal (h : Valid x t s) (move : x.internal i t s.1 u z) : Valid x u (z,s.2) :=
  h.after (fun rest => ⟨rest,move (player x) (s.2,rest)⟩)

theorem Valid.reply (h : Valid x t s) (request : x.uses i t s.1 r k) (ok : x.permits r s.2 val next) :
    Valid x (k val).1 ((k val).2,next) := by
  have typed := h.typed request
  apply h.after (i := i)
  intro rest
  refine ⟨(val,next)::rest,?_⟩
  rw [request]
  simp only [Request.reply,player,play,typed,ok,if_true,Except.map,applied]

end ViveProofs.Concurrency.External
