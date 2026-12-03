-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths.Physical

/-!
# A reached location

The worker has a lexical member certificate and a prefix of the
selected Reference invocation. Silent transitions and public
actions preserve this invariant. The current source query is
exactly the boundary reached by silent physical steps.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
open Core Reference Marked

variable {g : Checked} {ctx : Session g σ} {p : Program}

structure Active (p : Program) (ctx : Session g σ) (l : Location σ) : Prop where
  checked : Nonempty (Member p g l.name l.proc)
  running : Running ctx l.proc l.args l.pc l.slots l.mem l.host l.prior

theorem initial (family : Family p g) (root : (p.definition ctx.root).isSome) : Active p ctx (Location.initial ctx) :=
  ⟨family.covered ctx.selected root,Running.root ctx⟩

private theorem advance (trace : Approach ctx.policy q m dst t pc s) (old : Running ctx q xs pc s m h prior) :
    Running ctx q xs dst t m h prior := by
  induction trace with
  | here => exact old
  | jump fetch _ ih => exact ih (old.jump fetch)
  | op fetch ran none_ same _ ih => apply ih; simpa [none_,same] using old.step fetch ran

theorem Active.advance (live : Active p ctx a) (steps : Approach ctx.policy a.proc a.mem pc slots a.pc a.slots) :
    Active p ctx (a.advance pc slots) :=
  ⟨live.checked, Paths.advance steps live.running⟩

theorem Action.active (step : Action ctx a event b) (family : Family p g) (live : Active p ctx a) (visible : event.visible p) :
    Active p ctx b := by
  cases step with
  | enter fetch prep found local_ => exact ⟨family.local_ found visible,live.running.child fetch prep found local_⟩
  | reply fetch prep resp => exact ⟨live.checked,resp.resumed live.running fetch prep⟩
  | op fetch ran event =>
    have who := live.running.step fetch ran
    rw [event] at who
    exact ⟨live.checked,who⟩

theorem Step.active (step : Step p ctx a label b) (family : Family p g) (live : Active p ctx a) : Active p ctx b := by
  obtain ⟨_,_,_,path,action,visible,_⟩ := step
  exact action.active family (live.advance path) visible

theorem Active.next_iff (live : Active p ctx a) (family : Family p g) :
    (a.expose p).next p point ↔ Present p ctx a point := by
  obtain ⟨member⟩ := live.checked
  constructor
  · intro query
    obtain ⟨_,_,_,boundary,approach⟩ := member.locatePath family.aligned live.running query
    exact ⟨_,_,approach,boundary⟩
  · rintro ⟨_,_,path,site⟩
    exact site.next member family.aligned (Paths.advance path live.running)

theorem Present.prefix (site : Present p ctx a point) (live : Active p ctx a) :
    ∃ pc slots stack, Provider.Prefix g ctx.policy ctx.oracle ctx.proc ctx.args ctx.mem ctx.host
      ⟨a.proc,pc,slots⟩ stack a.mem a.host ∧ Boundary p a.name ctx a.proc pc slots a.mem point := by
  obtain ⟨pc,slots,steps,boundary⟩ := site
  obtain ⟨stack,path⟩ := (advance steps live.running).reached
  exact ⟨pc,slots,stack,path,boundary⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
