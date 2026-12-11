-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import ViveProofs.Concurrency.Communication.Service.Needs
import Vive.Compiler.Service.Trace

/-! A finite set of actual stock responses covers the service's
launch options. Check ordinary completion at the requested budget. -/
namespace ViveProofs.Concurrency.Communication.Service
open Vive.Core Reference Interleaving
open Scheduler (Task World)
open Vive.Compiler.Service.Launch (Profiles trace play)
open Interference.Full (Stock)

export Vive.Compiler.Service.Launch (selected step_same)

def Ordinary (raw : Result Stock) := ∃ ok slots h b w, raw = .ok (.returned (.returned ok slots) h b,w)

private def normal (out : Result Stock) : Result (PLift (Ordinary out)) :=
  match out with
  | .ok (.returned (.returned ..) ..,_) => .ok ⟨⟨_,_,_,_,_,rfl⟩⟩
  | .ok (.returned (.fault why) ..,_) | .error why => .error why
  | .ok _ => .error "the service exhausted its instruction budget"

def witness (p : Checked) (n : Nat) (t : Task) (w : World) :
    Result (PLift (∀ cfg, Ordinary (Schedule.run p cfg (policy cfg) t w (List.range n)))) := do
  let cases := trace Profiles.collect p 0 n t w {} (fun s x _ known => Profiles.single s x known) []
  let done ← Vive.Certification.all (P := fun x => Ordinary x.2) (fun x => normal x.2) cases.values
  return ⟨fun cfg => by
    obtain ⟨x,mem,eq⟩ := cases.complete cfg
    have ready := done.down x mem
    rw [←eq] at ready
    simpa only [play,List.range_eq_range'] using ready⟩

end ViveProofs.Concurrency.Communication.Service
