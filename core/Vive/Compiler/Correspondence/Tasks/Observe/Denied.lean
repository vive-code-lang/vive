-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Observe.Certificate

namespace Vive.Compiler.Correspondence.Tasks.Observe
open Core Reference

open Prefix (Plan Provided ranges remaining targets)
open Partition (view Represents)
open Calls (stage)
open Interleaving (noGrants)
open Interleaving.Schedule (run run_append)
open Interleaving.Execution (start)

variable {launch : Prefix.Certificate source p entry}

/-- From the actual named parent, declining parallel launch after
    the lexical checks yields an ordinary success carrying Err(0).
    The descriptor and complete initial memory are preserved. -/
theorem Certificate.declines (cert : Certificate launch)
    (args : Provided v launch.body.proc launch.plan.inputs launch.plan.root slots)
    (fits : launch.plan.fits v) (size : v.base.length < UInt64.size) (denied : policy.admitParallel = false) :
    ∃ ticks bs u out, run p cfg policy (start launch.body.proc slots banks) world ticks =
        .ok (.returned (.returned true out) noGrants bs,u) ∧
      out[launch.plan.root]? = some (view v.base) ∧ Published out (outputs launch.plan) cert.error.words ∧
      cert.error.shape.decode? (read out (outputs launch.plan)) = some launchError ∧ u.memory = world.memory := by
  let c := launch.caller
  let e := c.path.exit
  let q := launch.body.proc
  obtain ⟨k,w,initial,bs,pref,known,len,mem⟩ := c.passes (cfg := cfg) (policy := policy)
    (world := world) (banks := banks) args fits
  let call := e.invoke q initial banks
  let input := e.arguments initial
  let helper := call.enter c.helper.proc input bs
  have range_ := Plan.tiles c.linked_ size fits
  obtain ⟨_,_,parts,_,_⟩ := range_.parts (Represents.self v.base) (fun _ => rfl)
  have sent := e.inputs c.nonempty c.root c.cuts known fits
  have ne : targets launch.plan.children ≠ [] := by simpa [targets] using c.nonempty
  obtain ⟨ticks,bank,u,output,decline,done,mark,root,kept⟩ := cert.replies.declines (cfg := cfg) (world := w)
    (stack := [call.back]) (banks := bs) (saved := [call.save]) ne size parts sent denied
  change run p cfg policy (.active helper) w ticks = .ok (.active (stage helper bank 4 output),u) at decline
  obtain ⟨i,marker,valid⟩ := mark
  cases Option.some.inj (cert.observe.mark.symm.trans marker)
  obtain ⟨tail,task,read_,state⟩ := cert.observe.receives (cfg := cfg) (policy := policy) (p := p)
    (old := banks) (banks := bs) (final_ := bank) (w := u) len done valid root
  rw [cert.observe.outcome valid] at state
  change Heard _ _ .declined task at state
  cases state with
  | @declined out bs restored sent_ =>
    refine ⟨List.replicate k 0 ++ (ticks ++ tail),bs,u,out,?_,restored,sent_,cert.error.decodes sent_,kept.trans mem⟩
    rw [run_append,pref]
    change run p cfg policy (.active helper) w (ticks ++ tail) = _
    rw [run_append,decline]
    exact read_

end Vive.Compiler.Correspondence.Tasks.Observe
