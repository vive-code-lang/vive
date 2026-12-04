-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Requests.Meaning
import ViveProofs.Expressions.Resources.Requests.Caller

/-! A finite resource prefix expands to a physical prefix with its
    actual host state. At the final opaque boundary the native
    call may be ready directly or inside a suspended worker. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

namespace Requests
open Reference Lexical.Owned.Exact
open Lexical.SmallStep (raisedAt)
open Lexical.SmallStep.Requested (Watcher native Pending)
open ViveProofs.Divergence (Configuration Continues Segment)

open Interactions (Body)
open ViveProofs.Ownership.Divergence (config saved approach)
open Lexical.SmallStep (raised_here)
variable {p : Body} {ctx : Session g σ} {w : Watcher σ}

private theorem offered {a : Paths.Location σ} (fetch : a.proc.code[a.pc]? = some (.step (.call name ty args ws) y z))
    (prep : prepareCall a.slots args ws = .ok (some (xs,parents)))
    (h : MayAsk g policy oracle w name xs a.mem a.host) (ks : List Machine.Continuation) :
    Seen g policy oracle w (config a ks) := by
  cases h with
  | native found leaf seen => exact ⟨0,.here ⟨_,_,_,_,_,_,_,_,fetch,prep,_,_,found,leaf,seen⟩⟩
  | worker found local_ pending_ =>
    have tail := (pending_iff.mp pending_).under (saved a args parents y z) ks
    apply Seen.step _ tail
    exact .ordinary (Marked.stepCall fetch prep found (by simp [local_]))

private theorem waiting (family : Family p g) (active : Paths.Active p ctx a)
    (outside : Paths.Outside p (MayAsk g ctx.policy ctx.oracle w) (a.expose p)) (ks : List Machine.Continuation) :
    Seen g ctx.policy ctx.oracle w (config a ks) := by
  obtain ⟨_,_,req,_,run⟩ := outside
  obtain ⟨pc,slots,path,bound⟩ := (active.next_iff family).mp req
  cases bound with
  | call fetch prep _ => exact (offered (a := a.advance pc slots) fetch prep run ks).before (approach path ks)

theorem forward (family : Family p g) (active : Paths.Active p ctx a)
    (h : Asking p g ctx.policy ctx.oracle w (a.expose p)) (ks : List Machine.Continuation) :
    Seen g ctx.policy ctx.oracle w (config a ks) := by
  obtain ⟨events,b,moves,ask⟩ := h
  obtain ⟨b',physical,rfl⟩ := moves.target family active rfl
  obtain ⟨stack,path⟩ := Interactions.reach physical ks
  exact (waiting family (physical.active family active) ask stack).before path

end Requests

end ViveProofs.Expressions.Resources
