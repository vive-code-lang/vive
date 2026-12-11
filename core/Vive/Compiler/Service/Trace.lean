-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Step
import Vive.Core.Reference.Interleaving.Waiting.Tree
import Vive.Core.Reference.Interleaving.Execute

/-! Execute a supplied selector while refining the domain only when
the next instruction needs an unresolved launch parameter. -/
namespace Vive.Compiler.Service.Launch
open Core Reference Interleaving
open Scheduler (Task World)
open Runtime.Service (RunOptions)
open Domain (Refines)

abbrev Stock := Task × World

def play (p : Checked) (i fuel : Nat) (t : Task) (w : World) (cfg : RunOptions) :=
  Schedule.run p cfg (policy cfg) t w (List.range' i fuel)

def playWith (admitted : Bool) (pick : Nat → Nat) (p : Checked) (i fuel : Nat) (t : Task) (w : World) (cfg : RunOptions) :=
  Schedule.run p cfg (policy cfg admitted) t w ((List.range' i fuel).map pick)

private theorem move (pick : Nat → Nat) (same : (selected w.memory (pick i) t).read c = (selected w.memory (pick i) t).read d) :
    playWith admitted pick p i (n+1) t w c = (Scheduler.step p d (policy d admitted) (pick i) w t >>= fun u => playWith admitted pick p (i+1) n u.1 u.2 c) := by
  unfold playWith
  rw [List.range'_succ,List.map_cons,Schedule.run,step_same same]

private theorem spins {a : Scheduler.Activation} (site : a.frame.proc.code[a.frame.pc]? = some (.jump a.frame.pc)) :
    Scheduler.active p cfg policy_ a w = .ok (.active a,w) := by
  simp [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site]
  rfl

/-- A self-jump does not read launch options. A blocked protocol must
    preserve the state for every configuration represented here. -/
private def unchanged (s : Domain) (w : World) (a : Scheduler.Activation) : Bool :=
  match a.frame.proc.code[a.frame.pc]? with
  | some (.jump pc) => pc == a.frame.pc
  | some (.step (.protocol _) ..) =>
    Waiting.blocks w.protocols (Authority.action s.value a) &&
      a.held.1.1.isEmpty && (question a w.memory).tests.all s.fixedAt
  | _ => false

private theorem stationary (still : Waiting.allSelectable (unchanged s w) t) (member : s.has cfg)
    (ticks : List Nat) : Schedule.run p cfg (policy cfg admitted) t w ticks = .ok (t,w) := by
  have idle (tick : Nat) : Scheduler.step p cfg (policy cfg admitted) tick w t = .ok (t,w) := by
    apply Waiting.allSelectable_visit _ still
    intro a h
    unfold unchanged at h
    split at h
    · rename_i pc site
      rw [eq_of_beq h] at site
      exact spins site
    · simp only [Bool.and_eq_true] at h
      rw [active (Query.answer (Domain.ready h.2) member)]
      exact Waiting.blocked_active (by simpa using h.1.2) h.1.1
    · contradiction
  induction ticks with
  | nil => rfl
  | cons tick rest ih => rw [Schedule.run,idle]; exact ih

@[specialize] private def loop {g : RunOptions → Result Stock} (both : Split F) (admitted : Bool) (pick : Nat → Nat) (p : Checked) (finish : Accept domain g F)
    (i n : Nat) (t : Task) (w : World) (s : Domain)
    (sub : Refines s domain) (valid : ∀ cfg, s.has cfg → g cfg = playWith admitted pick p i n t w cfg) : F s :=
  match t with
  | .returned stop held banks =>
    finish s (.ok (.returned stop held banks,w)) sub (fun cfg h => (valid cfg h).trans Schedule.idle)
  | node => match n with
    | 0 => finish s (.ok (node,w)) sub valid
    | k+1 =>
      let query := selected w.memory (pick i) node
      divide both s query.tests fun next smaller known =>
        have refined : Refines next domain := fun cfg ok => sub cfg (smaller cfg ok)
        if steady : (query matches .fixed | .channel) && Waiting.allSelectable (unchanged next w) node then
          finish next (.ok (node,w)) refined (fun cfg ok =>
            (valid cfg (smaller cfg ok)).trans (stationary (Bool.and_eq_true_iff.mp steady).2 ok _))
        else match ran : Scheduler.step p next.value (policy next.value admitted) (pick i) w node with
        | .error why =>
          finish next (.error why) refined (fun cfg ok => by
            rw [valid cfg (smaller cfg ok),move pick (Query.answer known ok),ran]; rfl)
        | .ok (child,z) =>
          loop both admitted pick p finish (i+1) k child z next refined (fun cfg ok => by
            rw [valid cfg (smaller cfg ok),move pick (Query.answer known ok),ran]; rfl)

/-- The continuation receives a representative result and a proof
that every configuration in its domain computes exactly that result. -/
def traceWith (admitted : Bool) (pick : Nat → Nat) (p : Checked) (i n : Nat) (t : Task) (w : World) (s : Domain)
    (finish : Continue s (playWith admitted pick p i n t w) f) : Build s f :=
  loop Profiles.collect admitted pick p finish i n t w s (fun _ h => h) (fun _ _ => rfl)

def trace (both : Split F) (p : Checked) (i n : Nat) (t : Task) (w : World) (s : Domain)
    (finish : Accept s (play p i n t w) F) : F s :=
  loop both true id p finish i n t w s (fun _ h => h)
    (by intro cfg _; simp [play,playWith])

end Vive.Compiler.Service.Launch
