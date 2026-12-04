-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Hosted.Dispatch
import ViveProofs.Renderer.Hosted.Service

/-! Lift a one-step correspondence with a stateful provider to
    complete runs and all finite prefixes. The proof is independent
    of the C machine's representation of frames and memory. -/
namespace ViveProofs.Renderer.Hosted
open Vive.Core Reference
open Vive.C.Scalar.Foreign (Dispatch Host Trace)

structure Simulation (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (move : Dispatch α A R) (host : Host σ A R) (rel : Machine.Next → α → Prop) : Prop where
  step : ∀ {f ks m t st}, rel (.next f ks m) t → ∃ op, move t = some op ∧
    Matched (Provider.Step p policy oracle f ks m st) (Vive.C.Scalar.Foreign.Step host op st) rel
  stop : ∀ {r m t}, rel (.stop r m) t → move t = none

namespace Simulation
variable {p : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {move : Dispatch α A R} {host : Host σ A R} {rel : Machine.Next → α → Prop}

def From (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (s : Machine.Next)
    (st : σ) (r : Machine.Stop) (m : Memory) (last : σ) :=
  match s with
  | .stop v n => r = v ∧ m = n ∧ last = st
  | .next f ks n => Provider.Execution p policy oracle f ks n st r m last

theorem prepend (one : Provider.Step p policy oracle f ks m st next state)
    (done : From p policy oracle next state r n last) : Provider.Execution p policy oracle f ks m st r n last := by
  cases next with
  | stop _ _ => obtain ⟨rfl,rfl,rfl⟩ := done; exact .stop one
  | next _ _ _ => exact .next one done

variable (sim : Simulation p policy oracle move host rel)
include sim

theorem realizes (source : Provider.Execution p policy oracle f ks m st out n last) (same : rel (.next f ks m) target) :
    ∃ end_, Trace move host target st end_ last ∧ rel (.stop out n) end_ := by
  induction source generalizing target with
  | stop last =>
    obtain ⟨_,issue,pair⟩ := sim.step same
    obtain ⟨_,ran,eq⟩ := pair.forward last
    exact ⟨_,.step issue ran .refl,eq⟩
  | next first _ ih =>
    obtain ⟨_,issue,pair⟩ := sim.step same
    obtain ⟨_,ran,eq⟩ := pair.forward first
    obtain ⟨_,tail,out⟩ := ih eq
    exact ⟨_,.step issue ran tail,out⟩

theorem reflects (trace : Trace move host target st end_ last) (same : rel src target) :
    ∃ finish, rel finish end_ ∧ ∀ {v m}, finish = .stop v m → From p policy oracle src st v m last := by
  induction trace generalizing src with
  | refl => exact ⟨src,same,by rintro _ _ rfl; exact ⟨rfl,rfl,rfl⟩⟩
  | step issue ran _ ih =>
    cases src with
    | stop r m => rw [sim.stop same] at issue; cases issue
    | next f ks m =>
      obtain ⟨_,sent,pair⟩ := sim.step same
      cases Option.some.inj (sent.symm.trans issue)
      obtain ⟨_,step_,eq⟩ := pair.reverse ran
      obtain ⟨_,final,done⟩ := ih eq
      exact ⟨_,final,fun hit => prepend step_ (done hit)⟩

end Simulation
end ViveProofs.Renderer.Hosted
