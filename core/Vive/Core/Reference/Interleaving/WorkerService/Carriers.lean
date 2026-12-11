-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.WorkerService.Contracts

/-! # Inferring the origins of payloads from sending actors -/
namespace Vive.Core.Reference.Interleaving.WorkerService

open Effects
open Effects.Control (Contracts Thread)

private def portal (p : Checked) (contracts : Contracts) (t : Thread) : Option (Proc × Effects.Provider) := do
  let q ← p.findProc? t.active.name
  guard q.decl.nativeLeaf.isSome
  guard (t.active.pc == 1 || (t.active.pc == 0 && q.decl.callback.isNone))
  let c ← contracts q.decl
  return (q.decl,c)

private def passive (net : Progress.Network Thread) (p : Checked) (contracts : Contracts) (t : Thread) :=
  match portal p contracts t with
  | some (d,c) =>
    let e : Effects.Event := ⟨c.effect,.unknown,.immediate,.unknown,c.payload d []⟩
    Progress.Action.act e (Control.response d c t true contracts) (Control.response d c t false contracts)
  | none => net.head t

private def sending (p : Checked) (contracts : Contracts) (t : Thread) : Option (String × Control.Name) := do
  let (d,c) ← portal p contracts t
  guard (c.wait == .send)
  let i ← Control.payload d
  return (c.payload d [],t.active.slots[i]!)

/-- Propose names at the sender. A separate reachability check
    validates the proposals against the real queue protocol. -/
def candidates (p : Checked) (name : String) (contracts : Contracts := Proc.providerEffect) : Result (List (String × Control.Name)) := do
  let q ← p.procedure name
  -- Only a sending provider can propose a payload name. The real network
  -- is still checked with the empty set of names in this case.
  unless p.procs.any (fun q => (contracts q.decl).any (·.wait == .send)) do return []
  let contracts := {contracts with batches := some []}
  let base := Control.network p q contracts
  let scout := {base with head := passive base p contracts}
  let worlds ← Vive.Analysis.Reachable.reachableFromRoots [scout.initial] (Progress.successors scout)
  let emissions := worlds.flatMap fun w => w.actors.filterMap fun
    | (_,.run t) => sending p contracts t
    | _ => none
  return emissions.eraseDups

end Vive.Core.Reference.Interleaving.WorkerService
