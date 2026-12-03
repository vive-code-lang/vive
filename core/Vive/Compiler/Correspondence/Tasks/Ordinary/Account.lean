-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Ordinary.Certificate
import Vive.Compiler.Correspondence.Tasks.Ordinary.Issue
import Vive.Compiler.Correspondence.Tasks.Ordinary.Handle
import Vive.Compiler.Correspondence.Tasks.History.Parent

namespace Vive.Compiler.Correspondence.Tasks.Ordinary
open Core Reference

open History (Stamp Returned Part)
open Interleaving.Execution (start)
open Prefix (Values)

/-- Every completed run either refuses a failed input domain or
    accounts for the actual launches and the disposition of their
    result in the compiled parent. -/
def Account (cert : Certificate c p entry) (v : Values) (log : List Stamp) (finish : Returned) :=
  if cert.plan.fits v then
    ∃ outcome, Receipt p v log [] cert.plan.children cert.plan.fore outcome ∧
      Handled cert.body.proc cert.receive.both.success cert.ports cert.plan.slots cert.result.words p [] log finish outcome
  else finish.ok = false

theorem account (cert : Certificate c p entry) (args : cert.provided v slots)
    (run : Part p [] log (start cert.body.proc slots banks) finish) :
    Account cert v log finish := by
  unfold start at run
  rw [Interleaving.Entry.ungranted _ cert.free] at run
  have pre := Part.preflight (banks := banks) cert.path.walk (entered args) run
  rw [cert.tests] at pre
  unfold Account Plan.fits
  split <;> rename_i fit <;> simp only [fit,↓reduceIte] at pre
  rotate_left
  · exact pre
  obtain ⟨slots,known,part⟩ := pre
  let d := Prefix.atPC cert.body.proc cert.path.pc slots banks
  have child := Fork.opened (d := d) cert.fork known (fun _ _ r => cert.tree.delivers (captured known) r) rfl part
  obtain ⟨edge,frames,held,bs,more,mark,receipt⟩ := child
  have size : slots.size = Reply.width cert.body.proc := by
    rw [←known.size,cert.path.walk.width]
    simp [enter,cert.width,Reply.width]
  exact ⟨_,receipt,Branches.handles (a := d) cert.receive mark rfl size more⟩

end Vive.Compiler.Correspondence.Tasks.Ordinary
