-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Call
import Vive.Compiler.Correspondence.Tasks.Reply.Monitor
import Vive.Compiler.Correspondence.Tasks.Prefix

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Prefix (Setup Test Route Knows Exit atPC Provided)
open Interleaving.Execution (start)

theorem Part.preflight {call : Exit} (r : Route q call pc row tests) (known : Knows v row slots)
    (h : Part p path log (.active (atPC q pc slots banks)) finish) :
    if tests.all (Test.holds v) then
      ∃ s, Knows v call.row s ∧ Part p path log (.active (atPC q call.pc s banks)) finish
    else finish.ok = false := by
  induction r generalizing slots with
  | call site => exact ⟨slots,known,h⟩
  | @set pc row op dst term y tests no site write _ ih =>
    have next := h.compute write.compute site (fun _ _ => write.step known)
    exact ih (known.put dst (.value term)) next
  | @check pc no row a x b z y tests site reject l rr _ ih =>
    have cmp := h.forced site True.intro (fun _ _ _ => Prefix.tested known site l rr)
    cases cond : Test.holds v ⟨x,z⟩ <;> simp only [cond,List.all_cons,Bool.false_eq_true,↓reduceIte,
      Bool.false_and,Bool.true_and] at cmp ⊢
    · exact (cmp.terminal rfl reject).1
    · exact ih known cmp

theorem Part.passes (c : Setup plan p q) (args : Provided v q plan.inputs plan.root slots)
    (ex : Part p path log (start q slots banks) finish) :
    let e := c.path.exit
    if plan.fits v then
      ∃ out bs, Knows v e.row out ∧ out.size = Reply.width q ∧
        Part p path log (.active ((e.invoke q out banks).enter c.helper.proc (e.arguments out) bs)) finish
    else finish.ok = false := by
  unfold start at ex
  rw [Interleaving.Entry.ungranted _ c.free] at ex
  have ready := Part.preflight (banks := banks) c.path.route args.knows ex
  rw [c.guards] at ready
  unfold Prefix.Plan.fits
  split <;> rename_i fit <;> simp only [fit,↓reduceIte] at ready
  · obtain ⟨out,known,part⟩ := ready
    have size : out.size = Reply.width q := by
      rw [←known.size,c.path.route.width]
      simp [Prefix.initial,Reply.width]
    obtain ⟨b,called⟩ := Part.invoke (call := c.path.exit.invoke q out banks) part rfl c.path.route.site
      (prepare_empty out _) c.helper c.call
    exact ⟨out,b,known,size,called⟩
  · exact ready

end Vive.Compiler.Correspondence.Tasks.History
