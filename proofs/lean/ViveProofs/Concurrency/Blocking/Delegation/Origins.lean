-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Supplement

/-! # Inferring the origin of transferred channel handles

    Observe the sending actor in a network allowing either
    status at a native leaf. Its buffer can contain a handle
    named by the opening invocation on its parent's stack. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

namespace Delegation
open Effects.Control (Contracts Handles Thread)
open Reference.Interleaving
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
  let contracts := {contracts with batches := some []}
  let base := Control.network p q contracts
  let scout := {base with head := passive base p contracts}
  let worlds ← Vive.Analysis.Reachable.reachableFromRoots [scout.initial] (Progress.successors scout)
  let emissions := worlds.flatMap fun w => w.actors.filterMap fun
    | (_,.run t) => sending p contracts t
    | _ => none
  return emissions.eraseDups
end Delegation

end ViveProofs.Concurrency.Blocking
