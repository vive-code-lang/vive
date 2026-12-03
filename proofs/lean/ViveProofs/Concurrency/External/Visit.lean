-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.External.Active

/-! The selector chooses one occurrence through nested joins. The
    probing driver yields a local transition or the one request the
    selected actor will make under any driver and host state. -/
namespace ViveProofs.Concurrency.External
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

open Vive.Compiler.Correspondence
open Scheduling (Branch)

private theorem lift (b : Branch) (hit : b.selected i t) (inner : Interaction p cfg policy (i/2) admit t w u z req) :
    Interaction p cfg policy i admit (b.place t) w (b.place u) z req := by
  cases inner with
  | local_ move =>
    apply Interaction.local_
    intro σ driver host
    exact Interference.Full.nested hit (move driver host)
  | @call path r k issued call =>
    refine .call (.nested b issued) ?_
    intro σ driver host
    rw [Hosted.step,Branch.visit hit]
    change (Hosted.step driver p cfg policy (i/2) (w,host) t admit).map _ = _
    rw [call]
    cases r.reply driver host <;> rfl

theorem interaction (ran : inspect p cfg policy i w t admit = .ok (u,z,req)) :
    Interaction p cfg policy i admit t w u z req := by
  induction t generalizing i u with
  | active a => exact active ran
  | returned =>
    cases ran
    exact .local_ (fun _ _ => rfl)
  | joining a site cut l r il ir =>
    cases h : Scheduling.turn i l r with
    | child side =>
      cases side
      · let b : Branch := ⟨a,site,cut,.left,r⟩
        obtain ⟨child,rfl,move⟩ := Routing.moved b h ran
        exact lift b h (il move)
      · let b : Branch := ⟨a,site,cut,.right,l⟩
        obtain ⟨child,rfl,move⟩ := Routing.moved b h ran
        exact lift b h (ir move)
    | collect | propagate =>
      obtain ⟨same,all⟩ := Interference.Full.settled (fun _ => by rw [h]; simp) ran
      cases same
      exact .local_ (fun _ _ => all _ _ _)

def deliver (value : Answer) : Driver Unit := fun _ _ _ _ => .ok (value,())

/-- Supply a reply to the selected request. On suspension the
    returned task and world are exactly the inputs. -/
def supply (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (i : Nat) (w : World) (t : Task) (value : Answer)
    (admit : Activation → Bool := fun _ => true) : Result Stock :=
  (Hosted.step (deliver value) p cfg policy i (w,()) t admit).map fun (task,v,_) => (task,v)

theorem Uses.supply (h : Uses p cfg policy i admit t w r k) (reply : Answer) :
    supply p cfg policy i w t reply admit = .ok (k reply) := by
  unfold External.supply
  rw [h]
  rfl

theorem suspended (ran : inspect p cfg policy i w t admit = .ok (u,z,some r)) :
    u = t ∧ z = w ∧ supply p cfg policy i w t none admit = .ok (t,w) := by
  cases interaction ran with
  | call call hit => exact ⟨rfl,rfl,(Uses.supply hit none).trans (congrArg Except.ok call.suspended)⟩

theorem probe {d : Driver σ} (ran : Hosted.step d p cfg policy i (w,h) t admit = .ok (u,z,k)) :
    ∃ out, inspect p cfg policy i w t admit = .ok out := by
  induction t generalizing i u with
  | active a => exact active_probe ran
  | returned => exact ⟨_,rfl⟩
  | joining a site cut l r il ir =>
    cases turn : Scheduling.turn i l r with
    | child side =>
      cases side
      · let b : Branch := ⟨a,site,cut,.left,r⟩
        obtain ⟨child,_,move⟩ := Routing.moved b turn ran
        obtain ⟨⟨_,_⟩,step⟩ := il move
        exact ⟨_,Interference.Full.nested (b := b) turn step⟩
      · let b : Branch := ⟨a,site,cut,.right,l⟩
        obtain ⟨child,_,move⟩ := Routing.moved b turn ran
        obtain ⟨⟨_,_⟩,step⟩ := ir move
        exact ⟨_,Interference.Full.nested (b := b) turn step⟩
    | collect | propagate =>
      obtain ⟨_,all⟩ := Interference.Full.settled (fun _ => by rw [turn]; simp) ran
      exact ⟨_,all _ _ _⟩

end ViveProofs.Concurrency.External
