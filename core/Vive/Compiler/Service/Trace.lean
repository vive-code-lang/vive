-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Step
import Vive.Core.Reference.Interleaving.Execute

/-! Execute the stock selector while refining the domain only when
the next instruction needs an unresolved launch parameter. -/
namespace Vive.Compiler.Service.Launch
open Core Reference Interleaving
open Scheduler (Task World)
open Runtime.Service (RunOptions)
open Domain (Refines)

abbrev Stock := Task × World

def play (p : Checked) (i fuel : Nat) (t : Task) (w : World) (cfg : RunOptions) :=
  Schedule.run p cfg (policy cfg) t w (List.range' i fuel)

private theorem move (same : restrict (selected w.memory i t) c = restrict (selected w.memory i t) d) :
    play p i (n+1) t w c = (Scheduler.step p d (policy d) i w t >>= fun u => play p (i+1) n u.1 u.2 c) := by
  unfold play
  rw [List.range'_succ,Schedule.run,step_same same]

abbrev Continue (domain : Domain) (input : RunOptions → α) (goal : RunOptions → β) :=
  ∀ s x, Refines s domain → Fixed s input x → Build s goal

private def loop {g : RunOptions → Result Stock} {goal : RunOptions → α} (p : Checked) (finish : Continue domain g goal)
    (i n : Nat) (t : Task) (w : World) (s : Domain)
    (sub : Refines s domain) (valid : ∀ cfg, s.has cfg → g cfg = play p i n t w cfg) : Build s goal :=
  match t with
  | .returned stop held banks =>
    finish s (.ok (.returned stop held banks,w)) sub (fun cfg h => (valid cfg h).trans Schedule.idle)
  | node => match n with
    | 0 => finish s (.ok (node,w)) sub valid
    | k+1 =>
      resolve s (selected w.memory i node).tests fun next smaller known =>
        have refined : Refines next domain := fun cfg ok => sub cfg (smaller cfg ok)
        match ran : Scheduler.step p next.value (policy next.value) i w node with
        | .error why =>
          finish next (.error why) refined (fun cfg ok => by
            rw [valid cfg (smaller cfg ok),move (Query.answer known ok),ran]; rfl)
        | .ok (child,z) =>
          loop p finish (i+1) k child z next refined (fun cfg ok => by
            rw [valid cfg (smaller cfg ok),move (Query.answer known ok),ran]; rfl)

/-- The continuation receives a representative result and a proof
that every configuration in its domain computes exactly that result. -/
def trace (p : Checked) (i n : Nat) (t : Task) (w : World) (s : Domain)
    (finish : Continue s (play p i n t w) f) : Build s f :=
  loop p finish i n t w s (fun _ h => h) (fun _ _ => rfl)

end Vive.Compiler.Service.Launch
