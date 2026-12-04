-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths.Forward
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths.Backward

/-!
# Correspondence of finite prefixes

Both sides name the same active invocation, arguments, reply
history and states after each visible step. At the end, the next
lexical query matches a reached physical boundary.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
open Core Reference Marked

variable {g : Checked} {ctx : Session g σ} {p : Program}

theorem step_iff (f : Family p g) (live : Active p ctx a) :
    Move p (p.environment ctx) (a.expose p) event b ↔ Realizes p ctx a event b := by
  constructor
  · exact forward f live
  · rintro ⟨_,step,rfl⟩; exact backward f live step

theorem Walk.active (steps : Walk (Step p ctx) a trace b) (family : Family p g) (live : Active p ctx a) :
    Active p ctx b := by
  induction steps with
  | here => exact live
  | cons step _ ih => exact ih (step.active family live)

theorem Walk.source (steps : Walk (Step p ctx) a trace b) (family : Family p g) (live : Active p ctx a) :
    Walk (Move p (p.environment ctx)) (a.expose p) trace (b.expose p) := by
  induction steps with
  | here => exact .here
  | cons step _ ih => exact .cons (backward family live step) (ih (step.active family live))

theorem Walk.target (steps : Walk (Move p (p.environment ctx)) src trace dst) (family : Family p g)
    (live : Active p ctx a) (exposed : a.expose p = src) :
    ∃ b, Walk (Step p ctx) a trace b ∧ b.expose p = dst := by
  induction steps generalizing a with
  | here => exact ⟨a,.here,exposed⟩
  | cons step _ ih =>
    rw [←exposed] at step
    obtain ⟨j,actual,eq⟩ := forward family live step
    obtain ⟨b,tail,done⟩ := ih (actual.active family live) eq
    exact ⟨b,.cons actual tail,done⟩

theorem reach_iff (f : Family p g) (live : Active p ctx a) :
    Reach p (p.environment ctx) (a.expose p) trace dst point ↔ Seen p ctx a trace dst point := by
  constructor
  · rintro ⟨moves,query⟩
    obtain ⟨b,steps,eq⟩ := moves.target f live rfl
    exact ⟨b,steps,eq,((steps.active f live).next_iff f).mp (eq.symm ▸ query)⟩
  · rintro ⟨b,steps,rfl,site⟩
    exact ⟨steps.source f live,((steps.active f live).next_iff f).mpr site⟩

def Located (p : Program) (ctx : Session g σ) (dst : Focus σ) (point : Observation) :=
  ∃ q pc slots stack, g.findProc? dst.name = some q ∧
    Provider.Prefix g ctx.policy ctx.oracle ctx.proc ctx.args ctx.mem ctx.host ⟨q,pc,slots⟩ stack dst.mem dst.host ∧
    Boundary p dst.name ctx q pc slots dst.mem point

theorem Seen.located (f : Family p g) (live : Active p ctx a) (run : Seen p ctx a events dst point) : Located p ctx dst point := by
  obtain ⟨b,steps,rfl,site⟩ := run
  have active := steps.active f live
  obtain ⟨member⟩ := active.checked
  obtain ⟨pc,s,stack,path,at_⟩ := site.prefix active
  exact ⟨b.proc,pc,s,stack,member.lookup,path,at_⟩

theorem root_iff (f : Family p g) (ctx : Session g σ) (own : (p.definition ctx.root).isSome) :
    Reach p (p.environment ctx) (.start ctx.root ctx.args ctx.mem ctx.host) events dst point ↔
      Seen p ctx (Location.initial ctx) events dst point :=
  reach_iff f (initial f own)

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
