-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.External.Diagnostics
import ViveProofs.Concurrency.External.Plan

/-! Replay a successful schedule with a mathematical driver that
    returns precisely the original driver's permitted replies. A
    local condition on the replies seen by this schedule suffices
    to apply the whole-driver preservation theorems. -/
namespace ViveProofs.Concurrency.External
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

variable {σ : Type} {driver : Driver σ} {rule : Rule σ} {r : Request} {e : Session σ} {s : State σ}

open Classical in
noncomputable def restricted (rule : Rule σ) (d : Driver σ) : Driver σ := fun proc args m host =>
  match d proc args m host with
  | .error msg => .error msg
  | .ok (reply,next) => if rule ⟨proc,args,m⟩ host reply next then .ok (reply,next) else .error "out of contract"

theorem restricted_ok :
    r.reply (restricted rule driver) host = .ok (val,next) ↔ r.reply driver host = .ok (val,next) ∧ rule r host val next := by
  classical
  unfold Request.reply restricted
  cases run : driver r.declaration r.values r.memory host with
  | error why => simp [run]
  | ok pair =>
    obtain ⟨ans,after⟩ := pair
    change (if rule r host ans after then _ else _) = _ ↔ _
    by_cases ok : rule r host ans after <;> simp [ok] <;> rintro rfl rfl <;> assumption

/-- The rule need hold only where the actual driver returns a value. -/
def Allows (e : Session σ) (d : Driver σ) (rule : Rule σ) (t : Task) (s : State σ) (ticks : List Nat) :=
  CheckedPrefix e d t s ticks (fun r host => ∀ val next, r.reply d host = .ok (val,next) → rule r host val next)

theorem History.allows (h : History e driver t s ticks u z) : Allows e driver e.permits t s ticks := by
  intro _ _ _ _ _ _ eq ran seen _ _ got
  obtain ⟨_,_,reply,ok⟩ := h.supplied eq ran seen
  cases reply.symm.trans got
  exact ok

private theorem Allows.tail (h : Allows e driver rule t s (i::ticks)) (step : e.step driver i t s = .ok (u,z)) :
    Allows e driver rule u z ticks := by
  intro xs j ys t s r eq ran seen
  exact h (xs := i::xs) (ys := ys) (by simp [eq]) (by rw [Session.next,step]; exact ran) seen

private theorem Allows.head (h : Allows e driver rule t s (i::ticks))
    (step : e.step driver i t s = .ok (u,z)) :
    e.step (restricted rule driver) i t s = .ok (u,z) := by
  obtain ⟨⟨t',v,req⟩,seen⟩ := probe step
  cases interaction seen with
  | local_ act => exact (act _ _).trans ((act _ _).symm.trans step)
  | @call path r k _ uses =>
    rw [Session.step,uses] at step ⊢
    cases reply : r.reply driver s.2 with
    | error _ => simp [reply,Except.map] at step
    | ok pair =>
      obtain ⟨_,_⟩ := pair
      have permitted := h (xs := []) rfl rfl seen _ _ reply
      rw [(restricted_ok.mpr ⟨reply,permitted⟩),←reply]
      exact step

/-- Replay a successful schedule using a condition only on the
    actual native requests selected by its visited prefixes. -/
theorem Allows.replay (allow : Allows e driver rule t s ticks) (run : e.run driver t s ticks = .ok (u,z)) :
    e.run (restricted rule driver) t s ticks = .ok (u,z) := by
  induction ticks generalizing t s with
  | nil => exact run
  | cons i ticks ih =>
    obtain ⟨⟨v,k⟩,step,tail⟩ := Result.bind_ok run
    rw [Session.next,allow.head step]
    exact ih (allow.tail step) tail

theorem History.replay (h : History e driver t s ticks u z) (_ready : Valid e t s)
    (allow : Allows e driver rule t s ticks) :
    e.run (restricted rule driver) t s ticks = .ok (u,z) := allow.replay h.run

theorem History.restricted (h : History e driver t s ticks u z) (ready : Valid e t s) :
    e.run (restricted e.permits driver) t s ticks = .ok (u,z) :=
  h.replay ready h.allows

private theorem original (got : restricted rule driver d args m host = .ok (reply,after)) :
    driver d args m host = .ok (reply,after) :=
  ((restricted_ok (r := ⟨d,args,m⟩)).mp got).1

theorem event_actual (h : Hosted.Event (restricted rule driver) p cfg policy t w host u v after) :
    Hosted.Event driver p cfg policy t w host u v after := by
  induction h with
  | ordinary step act => exact .ordinary step act
  | wait q h => exact .wait q (original h)
  | call got => exact .call ⟨original got.reply,got.contract⟩
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem trace_actual (h : Hosted.Trace (restricted rule driver) p cfg policy t w host u v after) :
    Hosted.Trace driver p cfg policy t w host u v after := by
  induction h with
  | empty => exact .empty
  | step move _ ih => exact .step (event_actual move) ih

variable {bond : σ → Credit}

theorem restricted_respondent :
    Hosted.Respondent p names (restricted (session p names method cfg policy allow bond).permits driver) := by
  intro _ _ _ _ _ _ _ _ _ _ ok _
  exact ((restricted_ok (r := ⟨_,_,_⟩)).mp ok).2.1 _ rfl

theorem restricted_accounted (arena : method ≠ Method.regular) :
    Hosted.Accounted (restricted (session p names method cfg policy allow bond).permits driver) p bond := by
  constructor
  · intro _ _ _ _ _ ok
    exact ((restricted_ok (r := ⟨_,_,_⟩)).mp ok).2.2 arena
  · intro _ _ _ _ _ _ received
    exact ((restricted_ok (r := ⟨_,_,_⟩)).mp received.reply).2.2 arena

end ViveProofs.Concurrency.External
