-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Requests.Invocation

/-! Inspect the actual physical prefix up to the watched call. A
    completed operation extends the lexical history. A suspended
    operation either transfers control to its retained source
    body or reaches the watched call inside its supplier. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

namespace Requests
open Reference Lexical.Owned.Exact
open Lexical.SmallStep (raisedAt)
open Lexical.SmallStep.Requested (Watcher native Pending)
open ViveProofs.Divergence (Configuration Continues Segment)

open Interactions (Body)
open ViveProofs.Ownership.Divergence (config)
variable {p : Body} {ctx : Session g σ} {w : Watcher σ} {a : Paths.Location σ}

private theorem boundary (family : Family p g) (active : Paths.Active p ctx a)
    (here : Boundary p a.name ctx a.proc a.pc a.slots a.mem point)
    (run : Until g ctx.policy ctx.oracle w n (config a [])) : Reached p ctx w n a := by
  obtain ⟨member⟩ := active.checked
  have query := here.next member family.aligned active.running
  cases here with
  | ret fetch =>
    rename_i bit
    have last : Machine.advance g ctx.policy a.frame [] a.mem = .ok (.stop (.returned bit a.slots) a.mem) := by
      simp [Machine.advance,Paths.Location.frame,fetch,pure,Except.pure]
    obtain ⟨_,_,_,_,_,bad,_⟩ := run.ordinary last
    cases bad
  | item fetch _ =>
    obtain ⟨_,value⟩ := performed fetch rfl run
    exact .inr (applies fetch value rfl run)
  | text fetch =>
    obtain ⟨_,value⟩ := performed fetch rfl run
    exact .inr (applies fetch value rfl run)
  | release site ran _ _ one _ => exact .inr (applies site ran one run)
  | call site prep found => exact call family query site prep found run

theorem backward (family : Family p g) (active : Paths.Active p ctx a) (run : Until g ctx.policy ctx.oracle w n (config a [])) :
    Asking p g ctx.policy ctx.oracle w (a.expose p) := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    obtain ⟨member⟩ := active.checked
    obtain ⟨pc,s,point,_,fetch,path⟩ := member.approaches active.running
    let next := a.advance pc s
    have live : Paths.Active p ctx next := active.advance path
    obtain ⟨i,le,after_⟩ := advance path run
    rcases boundary family live fetch after_ with out | ⟨label,b,moved,vis,k,lt,later⟩
    · exact ⟨[],next.expose p,.here,out⟩
    · have ongoing := ih k (Nat.lt_of_lt_of_le lt le) (moved.active family live vis) later
      have one := Paths.Action.source family moved live vis
      exact ongoing.step one

theorem family (f : Family p g) (ctx : Session g σ) (own : (p.definition ctx.root).isSome) :
    Asking p g ctx.policy ctx.oracle w (.start ctx.root ctx.args ctx.mem ctx.host) ↔
      Pending g ctx.policy ctx.oracle w ctx.proc ctx.args ctx.mem ctx.host := by
  let active := Paths.initial f own
  rw [pending_iff]
  exact ⟨fun h => forward f active h [],fun ⟨_,h⟩ => backward f active h⟩

end Requests

end ViveProofs.Expressions.Resources
