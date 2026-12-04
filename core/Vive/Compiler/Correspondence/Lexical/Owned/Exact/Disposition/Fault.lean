-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition.Order

/-!
# Exact fault settlement under a verified lexical disposition

Each potential fault suspends its caller with the values named
by the source order. The stack of public calls determines the
sequence of these values without consulting runtime frames.
The resulting source relation and the deployed execution agree
on the fault, final memory and provider state.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition

open Core Reference Marked
open Paths (Focus Location Event Active)
open Interruption (Pending Origin Stack)
variable {g : Checked} {ctx : Session g σ} {p : Program}


open Interruption (Explained At)
variable {order : Order}

private theorem last (stop : At p ctx a origin ks) (active : Active p ctx a) (valid : Conforms p ctx order)
    (cause : origin.cause = .fault msg) : origin.final ks = order.after_ (a.expose p) [] origin := by
  cases stop with
  | native | text | item => cases cause
  | worker fetch prep found _ _ run =>
    cases cause
    have potential := (Provider.Interrupted.fault_iff.mp run).fault_potential found
    exact valid active fetch prep potential _

theorem settled (cut : Explained p ctx a events origin ks) (family : Family p g)
    (active : Active p ctx a) (valid : Conforms p ctx order) (cause : origin.cause = .fault msg) :
    origin.final ks = order.after_ (a.expose p) events origin := by
  induction cut with
  | here stop => exact last stop active valid cause
  | quiet path _ ih => exact ih (active.advance path) cause
  | go move vis later ih =>
    have stable := ih (move.active family active vis) cause
    cases move with
    | reply | op =>
      simpa [Interruption.suspended,Order.after_,Interruption.callers,Event.expose] using stable
    | enter fetch prep found _ =>
      have ended := later.ended
      rw [cause] at ended
      have potential := (Provider.Interrupted.fault_iff.mp ended).fault_potential found
      unfold Origin.final
      rw [Provider.Incident.settle_append,←Origin.final,stable,Interruption.suspended_enter fetch prep,cause]
      simp only [Event.expose,Order.after_,Interruption.callers,Order.snoc,Location.expose_start,Location.expose_mem,Location.expose_host]
      exact valid active fetch prep potential _

theorem fault_iff (family : Family p g) (ctx : Session g σ) (own : (p.definition ctx.root).isSome) (order : Order)
    (valid : Conforms p ctx order) :
    Fault p (p.environment ctx) (Failed g ctx.policy ctx.oracle) order ctx.root ctx.args ctx.mem ctx.host msg final k ↔
      Provider.Execution g ctx.policy ctx.oracle (Machine.frame ctx.proc ctx.args) [] ctx.mem ctx.host (.fault msg) final k := by
  have live := Paths.initial family own
  rw [faulted]
  constructor
  · rintro ⟨events,origin,cut,why,rfl,rfl⟩
    obtain ⟨ks,path⟩ := (family.interruptions ctx own).origin_iff.mp cut
    have ran := path.ended
    rw [settled path family live valid why,why] at ran
    exact Provider.Interrupted.fault_iff.mp ran
  · intro ran
    obtain ⟨events,origin,ks,cut,eq,host⟩ := (family.interruptions ctx own).unwind_iff.mp ran
    refine ⟨events,origin,cut.cut,cut.caused,?_,host⟩
    have same := settled cut.physical family live valid cut.caused
    simp only [Origin.final,cut.caused,Provider.Incident.settle] at same
    exact same.symm.trans eq

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition
